# Detailed proof supplement

The canonical [proof supplement](proofs/detailed_proofs.tex) now supplies the complete selected mathematical route to the unchanged main theorem. Read [READINESS_AUDIT.md](READINESS_AUDIT.md) and [READY_ROUTE.md](READY_ROUTE.md) for the completion assessment and current dependency order. The built [PDF](proofs/detailed_proofs.pdf) accompanies the source.

The supplement contains 225 indexed statements and 217 explicitly specified proof contracts. The selected route uses 204 proof units and one definition; retained conditional alternatives explain why these counts differ. No new Lean implementation or checker run was performed.

The final analytic section replaces all needed stochastic arguments by actual variational heat comparisons and constructs the finite weighted base. The bounded-flow proof closes the specialized wing characteristic premise. The explicit barrel spectral application checks lifted-test admissibility, and the final theorem preserves both original conjuncts. See [MATHLIB_DETERMINISTIC_LOWER.md](MATHLIB_DETERMINISTIC_LOWER.md).

Earlier sections construct the actual weak graph, convex density and compactness, spectra, interval/core separation, angular/radial calculus, traces and wing confinement. The finite-order Neumann section supplies the smooth heat realization, sharp gradient, closure continuity and barrel heat passage. The direct Gaussian upper route supplies eventual boundedness and the sqrt(e) upper asymptotic for the entire signed-ratio class.

The necessary radial correction remains explicit: local absolute continuity, L2 membership and finite weighted derivative energy are required. An a.e. classical derivative alone is insufficient. The original and refactored papers remain unchanged; the corrected statements and exact proofs are in this supplement and generated metadata.

`proofs/proof-index.json` contains every statement and proof. `proofs/proof-step-plan.json` adds dependencies, proposed files and acceptance conditions. `proofs/ready-route.json` selects the current route, and `proofs/dependency-instantiations.json` records the conditional-premise applications. These files are documentation, not proof certificates.

The optional Poisson comparison and original stochastic/path lemmas remain unproved outside the selected route. Historical unresolved descriptions in earlier sections are superseded only by the explicit later constructions and replacements, not by a blanket claim that every original interface exists.
