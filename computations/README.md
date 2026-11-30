# Computations for metric uncapacitated facility location

ChiaoWei Wang · National Yang Ming Chiao Tung University · Version 1

This archive accompanies the research paper on endpoint rounding for metric uncapacitated facility location with nonuniform opening costs. It contains finite examples, exact certificates, diagnostic searches and the records of the larger runs. The paper proves the cost guarantee and gives polynomial bounds for explicitly counted operations. The full running time of the solver in the standard bit model remains open. Counts and timings in this archive describe the recorded experiments.

## Reproduce the checks

Extract the archive and run the following command from its root with Python 3.13.2 or another compatible Python 3 interpreter. The default checks use its standard library.

```sh
python reproduce.py --verbose
```

The driver stops at the first failed check. It verifies the projective-plane stopping steps at orders two and three and compares graph-conditioning results with the archived rational record. For larger campaigns, use the explicit seed ranges and case counts listed in [the results and commands](records/RESULTS.md). The per-seed generators reconstruct the instances from the integer seeds. The campaign JSON files contain aggregate observations. The projective-plane JSON files contain individual runs. Wall-clock times depend on the execution environment.

The two original cumulative progress logs are also included. `records/proof_grid_campaign.jsonl` has 52 snapshots of the run over seeds 10,280,000 through 10,338,575, comprising 58,576 cases. `records/general_metric_campaign.jsonl` has 36 snapshots over seeds 7,290,000 through 7,367,712, comprising 77,713 cases. In each file the starting seed is constant, case counts, final seeds and elapsed times increase, and only the last line has status `complete`. The last JSON object equals its campaign summary in every field. Consecutive snapshot counts are cumulative and should not be added together.

| Question | Programs and evidence |
|---|---|
| Does finite greedy augmentation satisfy the proposed inequalities for the enumerated paths and fractional assignments? | `checks/check_finite_augmentation.py`, `checks/finite_greedy_path.smt2`, `notes/finite_greedy_path.md` |
| How do LP preprocessing, a single pivot, completion and the natural-LP gap behave on exact examples? | `checks/check_grid.py`, `checks/check_single_pivot.py`, `checks/check_completion.py`, `checks/check_gap_family.py` |
| Can the fixed-column-degree and independent-edge laws agree on each pivot row but differ after conditioning on the whole graph? | `checks/check_conditioning.py` enumerates both laws. `records/conditioning_exact.json` gives their exact rational values. |
| What was observed on compressed proof-parameter runs and general metrics? | `checks/compressed_endpoint.py`, `checks/certified_corpus.py`, `checks/metric_corpus.py`, `checks/projective_stress.py` and `records/`. Runs with neither an early certificate nor a completed schedule are marked as partial. |
| Which diagnostics use finite precision? | `checks/oracle_checks.py` uses double precision for potentials and times. `checks/conditional_checks.py` checks rational conditional expectations. `checks/group_drift.py` uses interval comparisons. `checks/check_clock.py` independently tests clock intervals. |
| Which examples check supplementary bounds? | `checks/pipage_certificate.py` covers a sufficient aggregate-distance condition. `checks/verify_three_facility.py` uses SciPy to propose witnesses and rational arithmetic to verify them for the enumerated shapes. See `notes/three_facility_gap.md` for the analytic argument. |

Input examples, the precise conventions and additional commands are given in [the computational guide in Traditional Chinese](notes/computational_guide_zh.md). Section and equation numbers in that guide and in historical records refer to the research draft used when the experiments were recorded.

### Optional external comparisons

To check the two published Bernstein tables, obtain the original `build/sections/certificates.tex` from the source distribution of *The Approximation Threshold for Metric k-Median*. The tested source revision is `adc7f1241b42e322a6451854ab7e4b4c146bf78a`. The expected SHA-256 of the appendix bytes is `16f916e6a2ccecb481a75e673d43c721953b991b7fe942c579480be0dba88f0a`. The independent checking program is included here. The external source is available through the [preprint record](https://doi.org/10.83295/by6r-muem).

```sh
python checks/verify_scalar_appendix.py certificates.tex
python reproduce.py --appendix certificates.tex
```

With Z3 4.15.3 installed, supply the executable location. The four solver files have nine, fourteen, ten and six queries respectively. Each negated obligation has the expected answer `unsat`.

```sh
python reproduce.py --z3 path/to/z3
python checks/verify_three_facility.py
python checks/check_conditioning.py --output my_conditioning.json
```

Only the three-facility Python driver in this block requires SciPy. The archive does not include external executables or the preprint's source files.

## Integrity and reuse

`SHA256SUMS` lists every other archive member. On systems with GNU coreutils, run `sha256sum -c SHA256SUMS` from the extracted directory. First-party software and the accompanying data and notes have different license terms. See [the license scope](LICENSES.md).
