# Completion audit for the mathematical proof path

The current goal is 100% mathematical autoformalization readiness for the unchanged main theorem, from the pinned Mathlib primitives with every needed intermediate deduction written and all hypotheses/dependencies accounted for. Lean code, scaffolding and checker runs remain deferred. Missing general infrastructure may not be silently assumed.

**The goal is not yet achieved.** Approximately 80% preparation is a coarse editorial estimate. The latest local Neumann regularity route closes substantial previous obligations, but the finite weighted-base hot/cold construction and its process/identification dependencies remain incomplete.

| Requirement | Current evidence and assessment |
|---|---|
| Preserve the exact target | Source hashes match. Both conjuncts, signed maxima, all sufficiently large dimensions, actual weak Neumann predicates, a.e. lower-witness simplicity and unrestricted supremum multiplicity are retained. |
| Detailed, Lean-friendly proof statements | 209 indexed statements addressing 90 of 115 nodes; 180 explicit proof steps. Coverage includes conditional arguments and does not measure completion. |
| Actual weak graph, compact forms, spectra and traces | Written constructions from pinned Hilbert, integration and elementary domain primitives. Original general packages are not imported as assumptions. |
| Core variance, parity, firstness and a.e. simplicity | Written Gaussian-ball marginal and actual weak spectral proofs. The new gradient application now supplies continuous representatives, interior positivity and signed normalization. |
| Actual positive-time smooth Neumann heat | Newly constructed by local difference quotients, finite reflection/embedding, chart estimates and finite spectral sums. The sufficient C4 Bernstein premise is supplied; a single infinite-order extension theorem is unnecessary. |
| Sharp gradient and closure heat theory | Full Neumann gradient/eigenfunction bounds, closure strong continuity and all positive-time time derivatives are now supplied. No classical corner normals or arbitrary mixed regularity are claimed. |
| Wing limits | Actual L2 confinement, eigenvalue convergence, eventual simplicity/oddness, uniformly bounded full suprema/Lipschitz constants, uniform core convergence and maximum normalization are supplied. Identification of the limiting wing profile and its heat application remain. |
| Barrel interface | Actual spectrum, uniform traces, zero extension of the outer kernel, weak heat residual, heat lift and both signed maxima are supplied for an actual fixed admissible finite base and every sufficiently large fiber dimension. This does not construct the desired finite base. |
| Analytic transverse OU mixing | Supplied for the actual Gaussian-ball weighted Neumann semigroup by the new two-point contraction estimate; invariant law follows from self-adjointness. Reflected path construction and stationarity remain separate. |
| Stochastic objects and identification, or replacement | Incomplete. Brownian/Gaussian process files exist in the pinned source; exact construction scope still needs checking. Reflected/killed solution maps, needed stochastic calculus and identification are not supplied by those filenames. |
| Actual finite weighted base | Incomplete. The hot/cold heat estimates, required uniformity and final application of the wing construction must be completed. |
| Exact ratio basics and upper estimate | Written signed-frontier positivity and ratio-one examples in every positive dimension, plus Gaussian heat eventual boundedness and sqrt(e) asymptotic upper bound. The old Poisson premise is optional and unused. |
| Full unchanged main theorem | Incomplete until the finite lower construction and final parameter/dependency closure are supplied. Conditional arithmetic or barrel interfaces are not a substitute. |
| Documentation integrity | Reference, exact source/JSON, preserved-source and combined import-graph checks pass. See QA.md for builds. These checks do not verify mathematics. |

Read `CURRENT_PROOF_PATH.md` and `MATHLIB_NEUMANN_REGULARITY.md` for the latest proof routes. The prior audit is preserved in `proofs/review/readiness-before-neumann-regularity.md`. Historical statements that smooth Neumann realization, the full gradient estimate or the barrel heat passage are unresolved are superseded by the latest explicit deductions. Remaining hot/cold and process dependencies are not superseded.

100% requires a complete noncircular route to the original target, with every needed intermediate proof or exact Mathlib theorem supplied and every application hypothesis justified. Neither more pages nor a successful build can establish that standard.
