# Future task: formalize the prepared convex hot-spots proof

This is a handoff for a later stage. The current user request authorized mathematical preparation only; no Lean implementation, scaffold or checker run should begin until the user starts formalization. The mathematical preparation is complete and audited in `READINESS_AUDIT.md`.

When implementation is authorized, formalize both conclusions of the exact `HotSpots.main` in the unchanged `Showcase.lean`. Read `ACCOUNT_HANDOFF.md`, `READINESS_RECHECK.md`, `CONTRACTS.md`, `READY_ROUTE.md`, `proofs/dependency-instantiations.json`, and the canonical `proofs/detailed_proofs.tex` first. `proofs/ready-route.json` gives the selected acyclic dependency order. It contains 204 proof units and one local definition; the larger step plan retains additional alternatives.

Use Mathlib db584cd6d46c92f209a44c0f1c829460d327499d and Lean 4.33.0. Preserve source hashes unless a later authorized implementation intentionally reorganizes files while preserving the exact definitions and final type. The focused audit notes and exact primitive source excerpts explain the available building blocks. Recheck exact declarations and application hypotheses while implementing; none of the newly prepared steps is kernel verified.

Implement the specific constructions supplied by the route using the existing primitives. Do not assume unavailable domain, trace, spectral, stochastic or transport packages; do not introduce axioms or broaden the task into unrelated general infrastructure. The current analytic route supplies the needed domain and heat deductions explicitly. Reflected SDE, stochastic calculus, diffusion identification, optional Poisson comparison and broader generic alternatives are unused, not obligations to implement.

The most recent construction is explained in `MATHLIB_DETERMINISTIC_LOWER.md`. It proves actual product heat, Gaussian pairings, core normalization and cold bounds, the boundary detector, all transverse estimates, bounded characteristic flow, wing heat estimates, the finite base and final assembly. The separate actual barrel spectral application includes the lifted Rayleigh-test admissibility check. `MATHLIB_NEUMANN_REGULARITY.md` and `MATHLIB_GAUSSIAN_UPPER.md` supply the other major routes.

Preserve all of these contracts:

- The original all-H1-test weak Neumann equation and Euclidean volume/norm.
- Positive first eigenvalue and a.e. simplicity for the constructed lower witnesses.
- Signed closure/frontier maxima and a positive boundary denominator.
- Arbitrary first-eigenvalue multiplicity in the supremum class.
- Every sufficiently large natural dimension, through p=d−k after one fixed finite base.
- Times → alpha → detector/cutoff → tau → b → D_* → n → m → ell → p.
- Unnormalized restricted Gaussian integrals where specified, and p before removal of heat regularization.

Reuse exact names and meanings of the existing Showcase definitions. Move reusable definitions to a separate definitions module before support files import them; do not create an import cycle through the unfinished main theorem. The earlier StatementAudit lemmas in `REUSE.md` were checked separately in the prior audit; recheck them when migrating them.

For each selected proof unit, read its exact statement, proof, dependencies and acceptance conditions in the step plan. Prove admissibility, integrability, trace identities and parameter uniformity at the point of use. Conditional lemmas are usable only with the construction recorded in the instantiation audit. The last upper corollary's unconditional bound is available before the lower proof; its conditional final implication must not become a circular premise.

Compile the smallest relevant target under the pin, inspect exact types and axioms, and preserve evidence outside generated metadata before rebuilding. Never count an unfinished proof or a declaration depending on new mathematical assumptions as complete. The original graph's blocked statuses are historical and its broad input packages are superseded by the selected route. Update formal-completion markers only with actual checked evidence; document validators currently expect none.

If implementation reveals a real mathematical gap, record and repair the explicit proof and dependency plan. Do not weaken the final statement or preserve a readiness label by hiding the issue.
