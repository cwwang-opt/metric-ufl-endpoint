# Theorems and scope

The input is a finite table of nonnegative rational opening costs and client–facility distances. The distances satisfy the four-point inequality induced by a metric. With \(m\) facilities and \(n\) clients, the executable endpoint requires \(n=0\) or \(m>0\).

| Question | Archived declaration | Result |
| --- | --- | --- |
| Which constant? | `UFL.EndpointConstant.fixed_point_unique`, `UFL.EndpointInterval.bracket` | The fixed point \(\rho=1+2\exp(-\rho)\) is unique and satisfies \(1.4630555133<\rho<1.4630555134\). |
| Which fractional benchmark? | `UFL.LPBridge.metric_ufl_integrality_gap` | For each supplied feasible rational LP solution in a pseudometric space, there is an integral opening set and assignment with cost at most \(\bigl(\rho-\frac{1}{200(m+1)}\bigr)\) times its fractional cost. |
| Which executable integral guarantee? | `UFL.DenseEndpoint.endpoint`, `UFL.OptimalEndpoint.endpoint` | The output serves all clients and its cost is bounded by \(\rho\,\mathrm{OPT}\), including when \(\mathrm{OPT}=0\). |
| What does the stream theorem count? | `UFL.BinaryStreamEndpoint.endpoint` | On an encoding of a valid input table, the solver returns a solution with that cost bound. A single polynomial in the input bit-string length bounds the sum of the program's declared front-end and rounding counters. |

Section 6's remaining question is the ordinary bit running time of a complete implementation from input to output. The return value called `work` in the stream theorem is `front + rounding`. Its meaning comes from the counter definitions. The theorem does not identify that sum with the transitions of a fixed ordinary bit-machine model. The release therefore leaves open the standard polynomial-time approximation conclusion at \(\rho\). The hardness results discussed in the manuscript are external literature.

## What can be checked

The restore script verifies the SHA-256 of all 328 restored Lean files, including the project library, audit driver, smoke-test source and 60 external library files. The project library lists 265 local modules. `KernelAudit.lean` asks for the axioms of 1,386 declarations. The archived responses list only `propext`, `Classical.choice` and `Quot.sound` across those declarations. Some declarations use a subset or no axioms. Six archived replay receipts identify the source, compiled object and checker by digest. Only the sources and replay records are included here. Rebuilding creates new compiled objects.

The head revision of a public repository, developments after the frozen snapshot, and programs omitted from the archive are outside this record. Reviewers can inspect exact hypotheses and quantifiers in the restored sources and repeat the proof check using the commands in [README.md](README.md).
