# Metric uncapacitated facility location — Lean verification, version 1

ChiaoWei Wang (2026)

For the endpoint \(\rho=1+2\exp(-\rho)\), the archived Lean theorems give an executable solution whose objective is at most \(\rho\) times the optimal integral objective. The full ordinary bit-time analysis of that program remains open in this release. The theorem names, data model and scope appear in [PUBLIC_SCOPE.md](PUBLIC_SCOPE.md).

## Restore and verify

Unzip this archive into a fresh directory. Python 3.9 or later can check the release manifest and restore the exact sources used for the recorded Lean check. The second command uses the public repository service and downloads the pinned dependency files and their original license.

~~~text
python restore.py --check-only
python restore.py --out restored-project
~~~

For offline restoration, supply a Git checkout containing the two pinned commits.

~~~text
python restore.py --git /path/to/upstream-checkout --out restored-project
~~~

The restored project can be checked afresh with Elan, Git and Lake. The first run requires network access to obtain the pinned Lean toolchain and Mathlib dependencies.

~~~text
cd restored-project
lake exe cache get
lake build UFL
lake env lean KernelAudit.lean
~~~

## Distribution and provenance

The reference snapshot SHA-256 is `811f200a9dafe7d041aa835905e0150745297c80fd24e14cf186231f89a5167f`. The public package includes project sources, dependency locks, a recorded axiom audit and selected replay receipts. Internal review notes and generated C diagnostics have been omitted. The original Lean sources, dependency settings and audit output are compared with the snapshot hashes after restoration. The public archive was prepared by source and record comparison. A fresh Lean compilation is a separate check.

Some proof files use the upstream project's declared module root in imports and theorem names. Distribution templates display this parameter explicitly as `{{dependency_root}}`. The restorer reads its value from the actual upstream import declaration, prints the provider and module name, then instantiates the templates. It verifies every upstream Git blob, restores the snapshot line endings, and checks every resulting project and dependency file against its archived SHA-256. The dependency supplies the finite-batch drift, geometry and analytic inequalities. Its original sources and license are retrieved intact from the provider. The stable repository identifier resolves to the provider's current public identity. [Official repository record](https://api.github.com/repositories/1407950271)

The revisions are `adc7f1241b42e322a6451854ab7e4b4c146bf78a` for the metric clustering development and `3344da59991ed94f9ba711217b29c1d760badfa6` for the linear programming interfaces. Each file's revision, object identifier and snapshot digest are listed in `provenance.json`. The checksummed release manifest is `SHA256SUMS`. It covers every other distributed file. Source control records and hashes identify the inspected versions. A new proof replay can be compared with the archived report.

## License scope

The project-authored proof sources, build settings, software templates and restoration script are available under the MIT License. Copyright © 2026 ChiaoWei Wang. [Full MIT license](LICENSE-MIT.txt)

The project-authored explanatory text and data, including the release guides, provenance inventory and project-generated audit records, are available under Creative Commons Attribution 4.0 International. Attribute ChiaoWei Wang and identify any changes when redistributing this material. [CC BY 4.0 legal code](https://creativecommons.org/licenses/by/4.0/legalcode.en)

Third-party software, adapted passages and notices retain their own licenses. Two project modules draw on identifiable upstream source passages. `UFL/Precision.lean` adapts the integral comparison from `Analysis/TaylorExpansion.lean` to variable order. `UFL/TaperScan.lean` implements the complete taper search on lists and shares proof lines with `Rounding/RationalTaperData.lean`. Their templates explicitly reference upstream line ranges, which are filled from the pinned source on restoration. The upstream passages and contributions in these adaptations remain under Apache License 2.0. The MIT grant covers the project's own contributions.

The two pinned components have the same original license text. It is reproduced in full in this distribution and installed under its original snapshot filename during restoration. Original source headers are preserved. Mathlib, its Lake dependencies and the Lean toolchain are obtained under their respective upstream terms. [Third-party license](THIRD-PARTY-LICENSE.txt)
