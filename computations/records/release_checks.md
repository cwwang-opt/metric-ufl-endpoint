# Verification of this computation release

The default Python driver and the optional scalar-appendix check ran with Python 3.13.2. Fourteen numerical output sections that also appear in `fast_checks.txt` agreed with the archived transcript after removal of elapsed-time fields. The new exact graph-conditioning check agreed with every field of `conditioning_exact.json`. The separate SciPy three-facility driver checked 178 primitive shapes and 2,585 polyhedral vertices. Its transcript is `three_facility_recheck.txt`.

Z3 4.15.3 returned `unsat` to each of the 39 supplied queries. The four files produced 9, 14, 10 and 6 answers, matching the historical record.

The long campaign JSON files and the historical transcript were copied byte for byte from the original verification archive. The release check used their existing observations and reran the short driver. The larger seed ranges and commands for repeating the long campaigns are listed in `RESULTS.md`.
