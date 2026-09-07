# Completed mathematical preparation handoff

The user's current goal was: **“Continue until we reach 100% autoformalization ready.”** The written mathematical preparation is now complete. The selected route supplies both conjuncts of the unchanged `HotSpots.main`, from the pinned primitives and explicit intermediate deductions. See `READINESS_AUDIT.md` for the completion assessment.

**100% here means mathematical preparation, not a Lean proof.** No new Lean implementation, scaffold or checker run was performed. The original `Showcase.lean` is unchanged and its final proof remains unfinished. Formal implementation is a later, separately authorized stage.

## Binding mathematical scope

Preserve signed closure/frontier maxima, the actual unrestricted all-H1-test weak Neumann identity, firstness, a.e. simplicity for the constructed lower witnesses, arbitrary multiplicity in the ratio supremum, and every sufficiently large dimension. Use the specified pinned Mathlib primitives and supplied specialized proofs; never replace an unproved construction by an axiom or an assumed interface. Do not broaden this into development of unrelated general infrastructure.

## Read first

1. `READINESS_AUDIT.md`, `READINESS_RECHECK.md`, `READY_ROUTE.md`, `CONTRACTS.md`, and the unchanged main statement.
2. `MATHLIB_DETERMINISTIC_LOWER.md`, `MATHLIB_NEUMANN_REGULARITY.md`, and `MATHLIB_GAUSSIAN_UPPER.md`.
3. The canonical `proofs/detailed_proofs.tex`, with `proofs/ready-route.json` and `proofs/dependency-instantiations.json`.
4. Exact pinned-source excerpts in `proofs/mathlib-*-source.txt`, and the corresponding focused audit notes.

The selected route contains 204 proof units and one local definition, all in an acyclic declared order. The entire supplement contains 225 statements and 217 proof-step contracts, including optional alternatives. The original 115-node graph and its blocked-input statuses remain historical provenance. Use the selected route rather than attempting to implement every broader original package.

## Final mathematical changes

The finite-order Neumann construction supplies actual spectral heat, the sharp gradient bound, closure continuity and positive-time derivatives. The final analytic section uses product spectra, Gaussian pairings, weak supersolutions and quadratic heat moments to prove core normalization, cold bounds and all transverse estimates. It constructs the bounded characteristic flow, identifies every wing profile, proves the actual wing heat bounds, constructs a finite simple weighted base, and checks the lifted barrel Rayleigh test and full spectral application. The final theorem applies the barrel and the Gaussian upper bound with the exact original quantifiers.

**No reflected process is needed by this route.** Original reflected-SDE, stochastic-calculus, diffusion-identification and optional Poisson statements remain unproved alternatives outside it. The selected proof does not silently certify those larger statements.

The parameter order is times → alpha → detector/cutoff → tau → b → D_* → n → m → ell → p. The finite base is fixed before the barrel dimension varies. The final substitution p=d−k supplies every large natural dimension.

## Source pin and integrity

Project: `/Users/lukasliehr/Desktop/HotSpots`.
Mathlib: `db584cd6d46c92f209a44c0f1c829460d327499d`; Lean 4.33.0. Read-only source access worked at `/home/lukas/TsirelsonNew/.lake/packages/mathlib` on `lukas@lemma.farm`.

Preserved SHA-256 values:

- `convex_hot_spots_sqrt_e.tex`: `46083040f6ed03465507a51881167495ac1747af7366ae602bdc526e50c8eef8`
- `convex_hot_spots_sqrt_e_refactored.tex`: `44d7f9a48e38b582f43568cbf777cbda91b390a2778a9502e04a3dc9f3206b09`
- `Showcase.lean`: `238726b71f807589ac8310e5e9a119fc2b8df742261b04635ec9bfcc7f7d9a17`

Canonical inputs are the supplement, expansion specifications, route updates, dependency-instantiation records and generator metadata. The separate `*-addition.tex` files are drafting records, not competing canonical sources. Historical milestone scripts must not be reapplied to current source; ordinary regeneration uses:

```sh
python3 blueprint/tools/index_proof_expansions.py
python3 blueprint/tools/build_proof_step_plan.py
python3 blueprint/tools/build_ready_route.py
python3 blueprint/tools/build_blueprint.py
python3 blueprint/tools/validate.py
```

See `QA.md` for actual build and archive status. Rebuild the supplement with latexmk, print/web from `blueprint/src`, then package with `blueprint/tools/package_blueprint.py` and verify CRC and every payload hash. An existing PDF or archive is not evidence that it includes later edits.

The next work, only when the user starts formalization, is to implement the selected route under the pinned toolchain and verify exact types, axioms and final dependency closure. `AGENT_PROMPT.md` gives that future handoff. Do not start Lean work merely because this preparation is complete.
