# Current mathematical preparation handoff

The user resumed work on 7 September 2026 with: **“Continue until we reach 100% autoformalization ready.”** Continue mathematical preparation autonomously. The earlier account-switch pause is superseded; its original handoff is retained in `proofs/review/account-switch-handoff-20260907.md`.

## Binding scope and completion standard

Prepare a completely rigorous mathematical path from the pinned Mathlib primitives to the unchanged `HotSpots.main` in `Showcase.lean`, with detailed proofs, explicit hypotheses and Lean-friendly dependency splits. Do not write Lean code, create a Lean scaffold or run the Lean checker at this stage. Do not assume missing infrastructure, introduce an axiom, or weaken the target. Concrete specialized deductions from existing primitives are allowed and must be written out.

Keep signed maxima, the actual all-H1-test weak Neumann equation, firstness, a.e. simplicity only for the constructed lower witnesses, arbitrary multiplicity in the supremum class, and **every sufficiently large dimension**. Report coarse preparation percentages at meaningful milestones. 100% requires every mathematical prerequisite and application dependency to be supplied; document counts and build success do not establish completion.

## Current status

**Approximately 80% mathematical preparation**, a coarse estimate with substantial uncertainty. The provisional weighted score is 79.75%; see `PROGRESS.md`. The full main theorem is still incomplete and is not yet ready for unrestricted autoformalization. No new Lean implementation or checker run has occurred. The actual main proof remains `sorry`.

The supplement now has **209 indexed statements addressing 90 of 115 original blueprint nodes**, and **180 individually specified proof steps**. These counts include conditional and partial coverage.

The Gaussian upper route supplies the needed eventual boundedness and asymptotic upper estimate sqrt(e) for the exact signed-ratio class. The former Poisson comparison is an optional unused alternative. A bounded re-review of its weak Gaussian comparison and finite heat-integral arguments found no new defect; this is not an independent audit of every earlier prerequisite.

The latest fourteen units in `MATHLIB_NEUMANN_REGULARITY.md` supply written proofs of:

- Local finite-order weak derivative estimates up to a smooth Neumann boundary, constructed by difference quotients, explicit finite reflection and an elementary high-order embedding.
- Actual positive-time Neumann heat realization via finite spectral sums. The Bernstein lemma uses a sufficient finite C4 extension; no infinite-order extension theorem is assumed.
- The sharp full Neumann heat/eigenfunction gradient bounds, closure strong continuity and bounded positive-time time derivatives.
- Actual core/wing continuous representatives, positive-half orientation, signed maximum normalizations, uniform core convergence and full-cylinder precompactness.
- Zero extension of the actual barrel outer-trace kernel, the exact weak ordinary-heat residual, uniform barrel traces and the heat/signed-maxima passage for a fixed admissible finite base.
- Analytic transverse OU mixing for the actual Gaussian-ball semigroup, from a two-point contraction proof. This does not construct a stationary reflected OU path.

These are authored mathematical proofs and source matches, not kernel-certified theorems.

## Exact remaining work

1. The finite weighted base's hot/cold heat estimates, with all uniformity and parameter choices required by the lower construction.
2. Reflected/killed process constructions, the stochastic-calculus inputs still used, and identification with the actual analytic semigroups—or a complete deterministic replacement. Analytic OU invariance/mixing alone does not establish path stationarity or coupling.
3. Identification of the limiting wing transport profile and completion of its finite-error heat application, using the now available uniform compactness and the existing local characteristic proofs.
4. Full application/dependency closure through the actual lower witnesses in every sufficiently large dimension and the exact final theorem.

The finite barrel interface now has its heat/regularity premises discharged for an actual admissible finite base. It does not construct a base having the required heat ratio. Do not treat the remaining finite-base interface as an assumption in the final theorem.

At the latest source inspection, pinned Mathlib contains `Probability/BrownianMotion/Basic.lean`, `GaussianProjectiveFamily.lean`, Gaussian process and Kolmogorov files. Their exact existence/modification scope still needs inspection; do not conflate Brownian predicates with construction, or with Ito/reflected SDE theory. The next investigation can focus on this remaining interface or a deterministic replacement while completing the wing application.

## Read in order

1. This file, `READINESS_AUDIT.md`, `PROGRESS.md`, `CONTRACTS.md`, and the actual unchanged main statement.
2. `CURRENT_PROOF_PATH.md`, `MATHLIB_NEUMANN_REGULARITY.md`, and `MATHLIB_GAUSSIAN_UPPER.md`.
3. The relevant exact statements and proofs in `proofs/detailed_proofs.tex`; generated `proofs/proof-step-plan.json` repeats their statements, proofs and dependencies.
4. Focused Mathlib audits and saved `proofs/mathlib-*-source.txt` before relying on a library primitive.

Earlier audits and the original blueprint graph preserve historical gaps. The current route updates supersede the older smooth-heat, pointwise-gradient and barrel-regularity blocker descriptions. The remaining process/finite-base gaps have not been removed.

## Source pin, canonical files and checks

Project: `/Users/lukasliehr/Desktop/HotSpots`.
Mathlib: `db584cd6d46c92f209a44c0f1c829460d327499d`, Lean 4.33.0. Read-only source access has worked over SSH at `/home/lukas/TsirelsonNew/.lake/packages/mathlib` on `lukas@lemma.farm`. No Lean invocation is authorized.

Immutable SHA-256 values:

- `convex_hot_spots_sqrt_e.tex`: `46083040f6ed03465507a51881167495ac1747af7366ae602bdc526e50c8eef8`
- `convex_hot_spots_sqrt_e_refactored.tex`: `44d7f9a48e38b582f43568cbf777cbda91b390a2778a9502e04a3dc9f3206b09`
- `Showcase.lean`: `238726b71f807589ac8310e5e9a119fc2b8df742261b04635ec9bfcc7f7d9a17`

Canonical inputs: `proofs/detailed_proofs.tex`, `proofs/expansion-specs.json`, `proofs/route-updates.json`, `helper-specs.json` and generator metadata. The separate `proofs/neumann-regularity-addition.tex` is a drafting record, not a second canonical source. Milestone scripts record this update; ordinary rebuilding uses the four commands below, not reapplication of milestone scripts.

```sh
python3 blueprint/tools/index_proof_expansions.py
python3 blueprint/tools/build_proof_step_plan.py
python3 blueprint/tools/build_blueprint.py
python3 blueprint/tools/validate.py
```

The last structural validation passed: exact JSON/TeX agreement, references, source hashes, proof-step DAG and the combined 44-module proposed import graph. These are documentation checks. See `QA.md` for the actual document-build and archive status; do not infer that an existing PDF or archive includes later source edits.

Build the supplement with `latexmk -pdf -interaction=nonstopmode -halt-on-error -outdir=blueprint/proofs/build blueprint/proofs/detailed_proofs.tex`. Build print/web from `blueprint/src` using its documented tools, then package with `python3 blueprint/tools/package_blueprint.py` and verify archive CRC and hashes. Formalization remains a later stage.
