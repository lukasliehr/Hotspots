# Account-switch checkpoint

The user requested a clean pause on 7 September 2026 to continue with another Codex account. Mathematical work has stopped at this checkpoint. Resume only when the user asks to continue. This file is the entry point for continuing the current preparation stage; AGENT_PROMPT.md concerns the later, separately authorized Lean implementation stage.

## Binding scope

- Prepare a fully rigorous, detailed mathematical path from the pinned Mathlib primitives to the unchanged main theorem in Showcase.lean. Split statements, helping results, proofs, hypotheses and dependencies in a Lean-friendly way.
- Do not write Lean code, create a Lean scaffold or run the Lean checker at this stage. Implementation will start later, when the user requests it.
- Respect the user's no-additional-infrastructure constraint. An unsupported general theory cannot be treated as an available Mathlib theorem or silently introduced as an axiom. Find a concrete proof from existing primitives, a sufficient specialized replacement, or record the remaining gap explicitly.
- Preserve the exact mathematical target. Keep signed maxima, the actual weak Neumann eigenproblem, firstness, the specified a.e. simplicity condition for lower witnesses, arbitrary multiplicity in the supremum class, and the quantifiers over every sufficiently large dimension.
- Report preparation progress in percent occasionally at meaningful milestones. Do not treat page counts, named lemmas, documentation builds or absence of Lean implementation as a correctness/completion measure.

## Current status

**About 70% mathematical preparation**, a coarse editorial estimate with a roughly 60–80% uncertainty range. PROGRESS.md gives the provisional weighting (67.25%, rounded coarsely). This is not a probability of correctness, a time estimate or a kernel-verification score.

The proof supplement contains **195 indexed statements addressing 89 of 115 blueprint nodes**, and the generated plan has **166 individually specified proof steps**. Coverage includes partial and conditional arguments. The main theorem is not proved completely, and unrestricted autoformalization of the whole result is not yet ready. Showcase.lean is unchanged and its main proof remains unfinished.

The latest eleven proof units in section 36 of proofs/detailed_proofs.tex supply a written proof of the upper conclusions actually needed by Showcase: eventual boundedness above of the exact signed-ratio sets and the asymptotic upper estimate sqrt(e). This is an authored mathematical argument, not a Lean-certified result. It uses actual weak Dirichlet heat, comparison with an explicit Euclidean Gaussian integral, and a finite heat-integral formula for the subcritical resolvent. It does not require the former Poisson rearrangement premise, a stochastic process or smooth Neumann heat realization.

For c > 1, the new route sets kappa(c) = (log(c) - 1 + 1/c)/2 > 0, delta_d = exp(-d*kappa(c)), E_d = exp(c*(d+2)/(2*d)), and proves C_cvx(d) <= E_d/(1-delta_d*E_d) on a sufficiently large tail. For fixed c the bound tends to exp(c/2); then c decreases to 1. A fixed choice c = 2 supplies the boundedness tail required before using real sSup comparisons. This proves the needed upper half independently of the lower construction.

The broader historical input:upper also asks for boundedness in every positive dimension. The current route supplies the eventual statement sufficient for the unchanged main theorem; it does not claim to have proved the broader unused small-dimensional assertion.

The final Gaussian corollary's implication to the full limit still assumes the lower-witness conclusion. Do not read that implication as a proof of the lower construction.

## Exact remaining work

1. Actual smooth Neumann heat realization needed to apply the already written smooth Bernstein estimate; further boundary heat regularity and limiting passages remain separate obligations.
2. The lower construction's stochastic processes, stochastic-calculus inputs and identification with the actual analytic semigroup, or a complete deterministic replacement supplying the same conclusions.
3. Uniform core/wing/barrel convergence and maxima conclusions where the preceding pointwise/heat bounds are still prerequisites. Written L2 and spectral convergence must not be promoted silently to uniform convergence.
4. Final application and dependency closure for the lower witnesses in every sufficiently large dimension, a.e. simplicity, the exact signed ratio and the full main theorem.

Seven steps still name larger prerequisite interfaces in the step plan: five stochastic interfaces, one smooth-heat interface, and the old Poisson alternative. The Poisson alternative is now explicitly optional and unused by the current route to main. Removing it does not remove the other six interfaces or all remaining mathematical obligations.

At resumption, review the newest Gaussian weak comparison and finite heat-integral arguments as ordinary mathematical quality control, then focus new work on the remaining lower/regularity route. Do not restart the completed upper investigation, add a Poisson axiom, or infer that the Dirichlet Gaussian comparison supplies smooth Neumann heat.

## Read in this order

1. This file, README.md, READINESS_AUDIT.md and PROGRESS.md.
2. CONTRACTS.md and the actual main statement in ../Showcase.lean.
3. CURRENT_PROOF_PATH.md, then MATHLIB_GAUSSIAN_UPPER.md for the latest upper route and its limitations.
4. proofs/detailed_proofs.tex and AUTOFORMALIZATION_STEPS.md; proofs/proof-step-plan.json contains the exact generated statements, proofs and dependencies.
5. The relevant focused MATHLIB_* audit and proofs/mathlib-*-source.txt before relying on a claimed library primitive.

Historical audits and the original blueprint graph are retained for provenance. Some older paragraphs describe gaps that later route updates replace. Use CURRENT_PROOF_PATH.md, READINESS_AUDIT.md and the newest focused audit to interpret those historical records. Original node statuses are not formal proof certificates.

Important latest labels are lem:dirichlet-heat-order, lem:spectral-heat-time-derivative, lem:positive-part-square-derivative, lem:gaussian-domain-integral, prop:dirichlet-gaussian-domination, lem:gaussian-volume-concentration, lem:dirichlet-heat-block-bound, prop:dirichlet-heat-resolvent-integral, prop:subcritical-bound-from-heat, thm:convex-upper-gaussian and cor:upper-gaussian-discharge. Their earlier prerequisites include the actual weak graph and compact spectrum, subcritical solution, signed eigenfunction majorant and volume Rayleigh bound.

## Sources, portability and rebuilding

The current project directory is /Users/lukasliehr/Desktop/HotSpots. The portable output/hotspots_blueprint.zip contains the blueprint, original sources, pinned project configuration, built documents and audit evidence. Extract it into a directory and open that directory with the other account. Reading the package needs no account credentials or remote access. Installed Mathlib and document-build runtimes are not bundled.

Mathlib source evidence is pinned to revision db584cd6d46c92f209a44c0f1c829460d327499d (Lean 4.33.0). Focused inspections used the actual source checkout and recorded signatures and hypotheses. They are not kernel checks or exhaustive library-absence proofs. Preserve the pin when checking further APIs.

The immutable source SHA-256 values are:

- convex_hot_spots_sqrt_e.tex: 46083040f6ed03465507a51881167495ac1747af7366ae602bdc526e50c8eef8
- convex_hot_spots_sqrt_e_refactored.tex: 44d7f9a48e38b582f43568cbf777cbda91b390a2778a9502e04a3dc9f3206b09
- Showcase.lean: 238726b71f807589ac8310e5e9a119fc2b8df742261b04635ec9bfcc7f7d9a17

Canonical editable inputs include proofs/detailed_proofs.tex, proofs/expansion-specs.json, proofs/route-updates.json, helper-specs.json and the generator metadata. Update canonical inputs before regenerating tasks, proof indexes and plans. Preserve separately any later implementation evidence; the generator initializes its original tasks as unverified. Proposed Lean file names in the documents are only a plan; no scaffold has been created during this stage.

From the project root, rebuild documentation metadata:

```sh
python3 blueprint/tools/index_proof_expansions.py
python3 blueprint/tools/build_proof_step_plan.py
python3 blueprint/tools/build_blueprint.py
python3 blueprint/tools/validate.py
```

Build the supplement from the project root:

```sh
latexmk -pdf -interaction=nonstopmode -halt-on-error -outdir=blueprint/proofs/build blueprint/proofs/detailed_proofs.tex
```

Build the original blueprint print/web outputs from blueprint/src with the documented tools on PATH:

```sh
latexmk -pdf -interaction=nonstopmode -halt-on-error -outdir=../print print.tex
plastex --config=plastex.cfg web.tex
```

After checking the outputs and updating QA.md, run python3 blueprint/tools/package_blueprint.py from the project root. Validate the resulting archive's CRC, its file hashes and structural validation after extraction. These are documentation checks, not proof verification. QA.md records the checks performed for this checkpoint.

## Copy-paste continuation prompt

> Continue the mathematical proof-path preparation in this folder. First read blueprint/ACCOUNT_HANDOFF.md, blueprint/READINESS_AUDIT.md and blueprint/CURRENT_PROOF_PATH.md. I want a fully rigorous path from the pinned Mathlib to the unchanged main result in Showcase.lean, with detailed proofs and Lean-friendly dependency splits. Do not write Lean code, create a Lean scaffold or run the Lean checker yet. Do not silently assume missing general infrastructure. Preserve the exact target and record remaining gaps honestly. The latest Gaussian route supplies the needed upper estimate; the main remaining work is the lower construction and its heat/regularity/stochastic prerequisites or a complete replacement. Resume from the recorded checkpoint and show preparation progress in percent occasionally. Formalization will start later.
