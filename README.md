# Endpoint Cost Bounds for Metric Uncapacitated Facility Location

ChiaoWei Wang · Department of Management Science, National Yang Ming Chiao Tung University

[Read the preprint (PDF)](paper/UFL_endpoint_research_note_v1.pdf) · [Archived version 1.0 on Zenodo](https://doi.org/10.5281/zenodo.24630978)

For metric uncapacitated facility location with \(m\) candidate sites and nonnegative rational costs, let \(\rho\) be the unique solution of \(\rho=1+2\exp(-\rho)\). Given any feasible rational solution to the natural LP, the deterministic rounding procedure returns a feasible integral solution of cost at most \(\rho-\frac{1}{200(m+1)}\) times the supplied fractional cost. Counting the intervals in a finite greedy augmentation gives the saving. A family of instances with increasing numbers of sites shows that the supremum of the LP integrality gap is \(\rho\).

A second theorem starts from the binary-encoded instance alone and bounds the returned opening and assignment costs together by \(\rho\,\mathrm{OPT}\). The formal development gives polynomial bounds for the operations it counts. A polynomial bound on the solver’s complete running time in the standard bit model remains open.

## Reading the proof

| Printed page | What to look for |
| --- | --- |
| 2 | Theorems 1.1 and 1.2 distinguish rounding a supplied LP solution from solving the input instance. See the [fractional rounding theorem](lean/project/UFL/ExecPipelineProof.lean) and the [binary-input theorem](lean/project/UFL/BinaryInput.lean). |
| 3 | Lemma 2.1 bounds the augmentation cost by keeping the number of intervals before applying the arithmetic–geometric mean inequality. The [augmentation proof](lean/project/UFL/Augment.lean) includes the interval charge and its finite sum. |
| 7 | Lemma 5.1 applies the averaged drift at a common pre-step state. Check whether the law of the selected pivot’s outgoing edges supplies every required moment. |
| 9 | Equation (7) puts the opening and connection coefficients on the same rational scale, using the finite gain from Lemma 2.1. |
| 11 | Proposition 8.1 computes the integral and fractional optima of the subset family. Its limiting ratio supplies the lower bound on the LP gap. The [finite-family checker](computations/checks/check_gap_family.py) evaluates examples. |
| 16 | Section 12 states which operations the [stream theorem](lean/project/UFL/BinaryStreamEndpoint.lean) counts. The [formal verification guide](lean/PUBLIC_SCOPE.md) lists the declarations, hypotheses and scope of the archived checks. |

## Running the checks

From the repository root, run the numerical and combinatorial checks with Python. The default command uses the standard library. The [computations guide](computations/README.md) lists the optional checks and the commands for the longer recorded runs.

```sh
python computations/reproduce.py --verbose
```

To rebuild the Lean project, use Python 3.9 or later, Git and Elan with Lake. The first command checks the local distribution manifest. The second restores the pinned sources into a fresh directory and verifies their hashes. Online restoration and the first build require network access. The [Lean guide](lean/README.md) also gives an offline source-restoration command for an existing checkout.

```sh
python lean/restore.py --check-only
python lean/restore.py --out restored-project
cd restored-project
lake exe cache get
lake build UFL
lake env lean KernelAudit.lean
```

## Citation and licenses

For the paper and its accompanying materials, cite ChiaoWei Wang, *Endpoint Cost Bounds for Metric Uncapacitated Facility Location*, version 1.0 (2026). [Zenodo DOI](https://doi.org/10.5281/zenodo.24630978) · [Citation metadata](CITATION.cff)

The paper, original research data and explanatory documentation are licensed under [CC BY 4.0](https://creativecommons.org/licenses/by/4.0/). The author’s original code is licensed under the [MIT License](lean/LICENSE-MIT.txt), copyright © 2026 ChiaoWei Wang. Third-party code and portions of adapted proofs retain their upstream licenses, including the Apache 2.0 passages in `Precision.lean` and `TaperScan.lean`. The supplements identify the affected passages, dependencies and notices. [Lean license scope](lean/README.md#license-scope) · [Third-party license](lean/THIRD-PARTY-LICENSE.txt) · [Computations license scope](computations/LICENSES.md)
