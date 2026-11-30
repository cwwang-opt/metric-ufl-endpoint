"""Restore a pinned Lean project and check its source and archived audit records.

Python 3.9+, standard library only. A local Git checkout is optional.
"""
import argparse
import base64
from concurrent.futures import ThreadPoolExecutor
from hashlib import sha1, sha256
import json
from pathlib import Path, PurePosixPath
import re
import subprocess
import sys
import time
from urllib.parse import quote
from urllib.request import urlopen


ROOT = Path(__file__).resolve().parent
TOKEN = "{{dependency_root}}"
STANDARD = {"propext", "Classical.choice", "Quot.sound"}
KEYS = {
    "UFL.EndpointConstant.fixed_point_unique", "UFL.EndpointInterval.bracket",
    "UFL.LPBridge.metric_ufl_integrality_gap", "UFL.ExecPipeline.solve_bound",
    "UFL.DenseEndpoint.endpoint", "UFL.OptimalEndpoint.endpoint",
    "UFL.MeasuredPolynomial.endpoint", "UFL.BinaryStreamEndpoint.endpoint",
    "UFL.RealizedRounding.end_to_end",
}


def check(ok, message):
    if not ok:
        raise ValueError(message)


def digest(data):
    return sha256(data).hexdigest()


def git_blob(data):
    return sha1(b"blob " + str(len(data)).encode() + b"\0" + data).hexdigest()


def path_under(directory, name):
    p = PurePosixPath(name)
    check(not p.is_absolute() and ".." not in p.parts and "\\" not in name and
          ":" not in name and name == p.as_posix(), "Unsafe relative path")
    target = (directory / Path(*p.parts)).resolve()
    check(directory.resolve() in target.parents, "Path exceeds output directory")
    return target


def verify_manifest():
    items = {}
    for line in (ROOT / "SHA256SUMS").read_text(encoding="utf-8").splitlines():
        h, name = line.split("  ", 1)
        check(re.fullmatch(r"[0-9a-f]{64}", h) and name not in items, "Invalid manifest entry")
        check(digest(path_under(ROOT, name).read_bytes()) == h, "Manifest mismatch: " + name)
        items[name] = h
    return len(items)


def fit_eol(data, expected, name):
    for trial in (data, data.replace(b"\n", b"\r\n"), data.replace(b"\r\n", b"\n")):
        if digest(trial) == expected:
            return trial
    raise ValueError("Pinned snapshot digest mismatch: " + name)


def get(url):
    for attempt in range(4):
        try:
            with urlopen(url, timeout=45) as response:
                return response.read()
        except OSError:
            if attempt == 3:
                raise
            time.sleep(2**attempt)


def records(audit, report):
    requested = re.findall(r"^#print axioms ([\w.']+)\s*$", audit, re.M)
    parsed = {}
    for match in re.finditer(
        r"^'([^'\r\n]+)' (?:depends on axioms:\s*\[([^\]]*)\]|does not depend on any axioms)\s*$",
        report, re.M,
    ):
        name, axioms = match.groups()
        check(name not in parsed, "Duplicate recorded declaration: " + name)
        parsed[name] = {s.strip() for s in axioms.split(",")} if axioms else set()
    check(len(requested) == len(set(requested)) == 1386 and set(requested) == set(parsed),
          "Audit requests differ from archived responses")
    check(KEYS <= parsed.keys() and all(parsed[k] <= STANDARD for k in parsed),
          "Key declaration missing or unfamiliar axiom")
    check(set.union(*parsed.values()) == STANDARD, "Unexpected axiom union")
    return len(parsed)


def restore(output, local):
    spec = json.loads((ROOT / "provenance.json").read_bytes())
    if local:
        def git_get(obj):
            return subprocess.check_output(["git", "-C", str(local), "cat-file", "blob", obj])
        bootstrap = git_get(spec["bootstrap_blob"])
        provider = "local Git object database"
    else:
        repo = json.loads(get("https://api.github.com/repositories/" + str(spec["repository"])))
        check(repo["id"] == spec["repository"], "Repository identifier changed")
        provider = repo["full_name"]
        entry = json.loads(get(repo["url"] + "/git/blobs/" + spec["bootstrap_blob"]))
        check(entry["encoding"] == "base64", "Unexpected blob transport")
        bootstrap = base64.b64decode(entry["content"])
    check(git_blob(bootstrap) == spec["bootstrap_blob"], "Wrong bootstrap object")
    match = re.search(rb"(?m)^import ([A-Za-z][A-Za-z0-9_]*)\.Combinatorics\.KMedian\.", bootstrap)
    check(match is not None, "Upstream module root missing")
    module_root = match.group(1).decode("ascii")
    print("Dependency source:", provider, "| declared module root:", module_root, flush=True)
    print("Pinned revisions:", ", ".join(spec["revisions"].values()), flush=True)

    def target(name):
        return path_under(output, name.replace(TOKEN, module_root))

    def save(name, data):
        dst = target(name)
        dst.parent.mkdir(parents=True, exist_ok=True)
        if dst.exists():
            check(dst.read_bytes() == data, "Refusing to overwrite different file: " + name)
        else:
            with dst.open("xb") as out:
                out.write(data)

    def fetch(item):
        version = spec["revisions"][item["revision"]]
        source_path = item["upstream"].replace(TOKEN, module_root)
        dst = target(item["target"])
        if dst.is_file() and digest(dst.read_bytes()) == item["sha256"]:
            return
        if local:
            data = git_get(version + ":" + source_path)
        else:
            url = "https://raw.githubusercontent.com/" + quote(provider, safe="/") + "/" + version + "/" + quote(source_path, safe="/")
            try:
                data = get(url)
            except OSError:
                entry = json.loads(get(repo["url"] + "/git/blobs/" + item["git_blob"]))
                check(entry["encoding"] == "base64", "Unexpected fallback transport")
                data = base64.b64decode(entry["content"])
        check(git_blob(data) == item["git_blob"], "Git object mismatch: " + source_path)
        save(item["target"], fit_eol(data, item["sha256"], source_path))

    with ThreadPoolExecutor(max_workers=4) as pool:
        list(pool.map(fetch, spec["external"]))
    for item in spec["project"]:
        data = path_under(ROOT, item["public"]).read_bytes()
        if item["template"]:
            data = data.replace(TOKEN.encode(), module_root.encode())
        if "upstream_lines_from" in item:
            donor = target(item["upstream_lines_from"]).read_bytes().splitlines()

            def include(match):
                start, end = int(match[1]), int(match[2])
                check(1 <= start <= end <= len(donor), "Invalid dependency line range")
                eol = match[3]
                return b"".join(line + eol for line in donor[start-1:end])

            data = re.sub(rb"(?m)^\{\{dependency_lines (\d+) (\d+)\}\}(\r?\n)", include, data)
        check(digest(data) == item["sha256"], "Rendered source differs: " + item["target"])
        save(item["target"], data)

    def read(name):
        return target(name).read_bytes()

    audit = read("KernelAudit.lean").decode()
    report = read("verification/axioms.txt").decode()
    count = records(audit, report)
    project = {item["target"] for item in spec["project"]}
    modules = {p[:-5].replace("/", ".") for p in project if p.startswith("UFL/") and p.endswith(".lean")}
    check(modules == set(read("verification/verified-modules.txt").decode().splitlines()),
          "Project module list differs")
    check(modules == set(re.findall(r"^import (\S+)\s*$", read("UFL.lean").decode(), re.M)),
          "Library imports differ")
    for name in KEYS:
        parts = name.split(".")
        source = "UFL/ExecPipelineProof.lean" if name == "UFL.ExecPipeline.solve_bound" else "/".join(parts[:-1]) + ".lean"
        text = read(source).decode()
        check(re.search(r"\btheorem\s+" + re.escape(parts[-1]) + r"\b", text) and
              f"namespace {'.'.join(parts[:-1])}" in text, "Source declaration missing: " + name)
    receipts = [n for n in project if n.startswith("verification/leanchecker/") and n.endswith(".json")]
    for n in receipts:
        record = json.loads(read(n))
        check(digest(read(record["module"].replace(".", "/") + ".lean")) == record["source"],
              "Replay source digest mismatch: " + n)
        expected = "replaying " + record["module"]
        check(read(n[:-5] + ".txt").decode().strip() == expected, "Replay diagnostic mismatch")
    all_files = spec["project"] + spec["external"]
    print(f"Verified {len(all_files)} restored files, {len(modules)} project modules, "
          f"{count} archived axiom responses, and {len(receipts)} replay source receipts.")
    print("Verified output directory:", output)


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--git", type=Path, help="read the two pinned revisions from an existing local checkout")
    parser.add_argument("--out", type=Path, default=Path("restored-project"))
    parser.add_argument("--check-only", action="store_true", help="verify the distribution manifest, offline")
    args = parser.parse_args()
    print("Verified public manifest entries:", verify_manifest(), flush=True)
    if not args.check_only:
        restore(args.out.resolve(), args.git)


if __name__ == "__main__":
    try:
        main()
    except (OSError, ValueError, subprocess.CalledProcessError) as error:
        sys.exit(str(error))
