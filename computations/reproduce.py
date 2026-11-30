"""Re-run the companion checks after extracting the verification package."""
import argparse
import json
import os
import subprocess
import sys
import tempfile
from pathlib import Path


ROOT = Path(__file__).resolve().parent


def check(label, command, verbose=False):
    env = {**os.environ, "PYTHONUTF8": "1", "PYTHONIOENCODING": "utf-8"}
    result = subprocess.run(command, cwd=ROOT, env=env, capture_output=True, text=True, encoding="utf-8")
    if result.returncode:
        raise RuntimeError(f"{label}\n{result.stdout}\n{result.stderr}")
    print(f"OK  {label}", flush=True)
    if verbose:
        print(result.stdout.strip(), flush=True)
    return result.stdout.strip()


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--appendix", type=Path, help="Source appendix at build/sections/certificates.tex")
    parser.add_argument("--z3", type=Path, help="Optional path to a Z3 executable")
    parser.add_argument("--verbose", action="store_true")
    args = parser.parse_args()
    scripts = [
        ("Natural LP trimming and rational grid", "check_grid.py", []),
        ("Finite LP-gap witnesses", "check_gap_family.py", []),
        ("Finite greedy augmentation, exact rational arithmetic", "check_finite_augmentation.py", []),
        ("Enumerated single-pivot outcomes", "check_single_pivot.py", []),
        ("Weighted ball completion and backup", "check_completion.py", []),
        ("End-to-end small-grid diagnostic", "end_to_end.py", []),
        ("Compressed proof-grid rounds and expanded cross-check", "compressed_endpoint.py", ["--check"]),
        ("Independent primal-dual corpus on the proof grid", "certified_corpus.py", ["--cases", "8"]),
        ("General metrics with LP primal-dual certificates", "metric_corpus.py", ["--cases", "8"]),
        ("Direct rounding certificate for bounded aggregate distances", "pipage_certificate.py", ["--check"]),
        ("Enumerated local drift smoke test", "oracle_checks.py", ["--cases", "80"]),
        ("Exact conditional expectations with weighted completion", "conditional_checks.py",
         ["--cases", "80", "--packing"]),
    ]
    for label, script, parameters in scripts:
        check(label, [sys.executable, str(ROOT/"checks"/script), *parameters], args.verbose)
    with tempfile.TemporaryDirectory() as scratch:
        observation=Path(scratch)/"projective.json"
        check("Projective-plane examples requiring successive pivots",
              [sys.executable, str(ROOT/"checks"/"projective_stress.py"), "--q", "2", "3",
               "--output", str(observation)], args.verbose)
        runs=json.loads(observation.read_text(encoding="utf8"))["runs"]
        if [r["first_weak_certificate"] for r in runs] != [2,3]:
            raise AssertionError("Unexpected projective-plane certificate steps")
    result = check("Independent and fixed-degree graph conditioning",
                   [sys.executable, str(ROOT/"checks"/"check_conditioning.py")], args.verbose)
    if json.loads(result) != json.loads((ROOT/"records"/"conditioning_exact.json").read_text(encoding="utf-8")):
        raise AssertionError("Conditioning result differs from the archived rational record")
    if args.appendix:
        check("Bernstein tables read from the official appendix",
              [sys.executable, str(ROOT/"checks"/"verify_scalar_appendix.py"),
               str(args.appendix.resolve())], args.verbose)
    if args.z3:
        for name, expected in [("endpoint_scalar.smt2", 9), ("finite_greedy_path.smt2", 14), ("rounding_algebra.smt2", 10),
                               ("three_facility.smt2", 6)]:
            output = check(name, [str(args.z3.resolve()), "-smt2", str(ROOT/"checks"/name)], args.verbose)
            answers = [line.strip() for line in output.splitlines()
                       if line.strip() in {"sat", "unsat", "unknown"}]
            if answers != ["unsat"] * expected:
                raise AssertionError(f"Unexpected SMT answers: {answers}")


if __name__ == "__main__":
    main()
