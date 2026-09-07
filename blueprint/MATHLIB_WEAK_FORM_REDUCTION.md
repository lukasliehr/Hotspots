> **Current completion update:** the selected mathematical route is complete; see [READINESS_AUDIT.md](READINESS_AUDIT.md), [READY_ROUTE.md](READY_ROUTE.md) and [MATHLIB_DETERMINISTIC_LOWER.md](MATHLIB_DETERMINISTIC_LOWER.md). Earlier unresolved-status descriptions below record prior milestones. The explicit later constructions and analytic replacements determine current scope; no Lean completion is claimed.

# Exact weak-gradient forms and the interval spectral construction

This 7 September 2026 follow-up inspected the pinned Mathlib source at `db584cd6d46c92f209a44c0f1c829460d327499d`. It adds mathematical proofs and source evidence, with no new Lean code or compiler check. Read the saved excerpts in [mathlib-weak-form-source.txt](proofs/mathlib-weak-form-source.txt); the source excerpts include surrounding assumptions and namespaces.

The supplement now constructs the exact weak-gradient Hilbert graph, its variational resolvent and its equivalence with the Showcase eigenfunction predicates. On an interval, it also proves compactness and constructs the full mixed/Neumann spectral realization. These are substantive reductions of the previous obligations. They do not establish higher-dimensional density, compactness, traces, Markov heat properties or stochastic identities.

## Existing Mathlib components

| Declaration / object | Import | Precise use and limits |
|---|---|---|
| `MeasureTheory.Lp`, `MeasureTheory.L2.innerProductSpace`, `MeasureTheory.L2.inner_def` | `Mathlib.MeasureTheory.Function.L2Space` | Existing a.e. quotient and integral inner product, with standard completeness. Use restricted volume as the measure. Scalar/vector representatives must still be connected to the source predicates. |
| `MeasureTheory.MemLp.integrable_sq`, `MeasureTheory.L2.integrable_inner` | Same | Actual integrability of scalar squares and L2 inner products. Bochner integrals defaulting to zero outside their integrable cases cannot replace these checks. |
| `WithLp.instProdInnerProductSpace`, `WithLp.prod_inner_apply` | `Mathlib.Analysis.InnerProductSpace.ProdL2` | Existing Hilbert product for `WithLp 2 (E × F)`, with sum of component inner products. The default product norm is different. |
| `IsOpen.ae_eq_zero_of_integral_contDiff_smul_eq_zero` | `Mathlib.Analysis.Distribution.AEEqOfIntegralContDiff` | Locally integrable on an open set; all ambient smooth compact tests have `tsupport` inside it. The integral is ambient, and the conclusion is ambient-a.e. with a membership implication. Zero extension/restriction handles these interfaces. |
| `InnerProductSpace.toDual`, `InnerProductSpace.toDual_symm_apply` | `Mathlib.Analysis.InnerProductSpace.Dual` | Riesz representation on a complete Hilbert space. For real scalars the conjugate-linear distinction disappears. This constructs each resolvent lift from the bounded test functional. |
| `ContinuousLinearMap.adjoint` | `Mathlib.Analysis.InnerProductSpace.Adjoint` | Existing adjoint between complete Hilbert spaces. The resolvent is `J` composed with its adjoint, so no unbounded-operator library is needed for this part. |
| `ContinuousLinearMap.orthogonalComplement_iSup_eigenspaces_eq_bot` | `Mathlib.Analysis.InnerProductSpace.Spectrum` | The infinite-dimensional compact self-adjoint theorem, in the final `ContinuousLinearMap` namespace section. It requires actual `IsCompactOperator T` and `T.IsSymmetric`. It gives density of the span of eigenspaces, not the paper's entire ordered spectral interface in one call. |
| `ContinuousLinearMap.finite_dimensional_eigenspace` | Same | Finite-dimensionality at a nonzero eigenvalue of a compact operator. The supplement also spells out the compactness contradiction, then proves finiteness above a threshold, ordering and min–max. |
| `BoundedContinuousFunction.arzela_ascoli` and its variants | `Mathlib.Topology.ContinuousMap.Bounded.ArzelaAscoli` | Compactness from a common compact range and equicontinuity, on a compact domain. Use the closed interval subtype, existing bounded-continuous-map representation and the explicit H1 bound/modulus. Relative compactness supplies the convergent subsequence. |

Primary sources: [L2 spaces](https://github.com/leanprover-community/mathlib4/blob/db584cd6d46c92f209a44c0f1c829460d327499d/Mathlib/MeasureTheory/Function/L2Space.lean), [Hilbert product](https://github.com/leanprover-community/mathlib4/blob/db584cd6d46c92f209a44c0f1c829460d327499d/Mathlib/Analysis/InnerProductSpace/ProdL2.lean), [fundamental lemma](https://github.com/leanprover-community/mathlib4/blob/db584cd6d46c92f209a44c0f1c829460d327499d/Mathlib/Analysis/Distribution/AEEqOfIntegralContDiff.lean), [Riesz](https://github.com/leanprover-community/mathlib4/blob/db584cd6d46c92f209a44c0f1c829460d327499d/Mathlib/Analysis/InnerProductSpace/Dual.lean), [compact spectrum](https://github.com/leanprover-community/mathlib4/blob/db584cd6d46c92f209a44c0f1c829460d327499d/Mathlib/Analysis/InnerProductSpace/Spectrum.lean), [Arzelà–Ascoli](https://github.com/leanprover-community/mathlib4/blob/db584cd6d46c92f209a44c0f1c829460d327499d/Mathlib/Topology/ContinuousMap/Bounded/ArzelaAscoli.lean).

`Mathlib.Analysis.Distribution.Sobolev` also exists in this checkout. Its subject is whole-space Bessel-potential Sobolev spaces defined via tempered distributions and Fourier multipliers. Its presence is not a proof of domain H1 smooth density, boundary traces, or the exact weak-gradient equivalence on a nonsmooth bounded domain. The direct graph construction here avoids having to identify those Fourier spaces with the source predicate merely to construct a Hilbert space.

## Construction and dependency order

1. Prove the compact-test integral is a continuous functional on the existing Hilbert product. All integrals are genuinely integrable.
2. Prove weak-gradient uniqueness coordinate by coordinate using the fundamental lemma. Preserve a.e. invariance of both representatives.
3. Define the exact weak-pair subspace by the intersection of its closed test kernels. This proves completeness, weak-gradient closedness, and injectivity of first-coordinate inclusion.
4. Introduce a positive bounded weight only into L2 inner products and energy. Keep the weak derivative identity unweighted.
5. Prove smooth functions and finite-volume constants are admissible tests. Prove a zero gradient forces a constant on a connected domain by local mollification, distributional test convergence and a countable cover.
6. Match every source test pair with an element of the graph and conversely. For a first positive eigenpair, simplicity is exactly the one-dimensional a.e. eigenspace condition.
7. Use Riesz on the complete graph or a proved closed mixed subspace to define the resolvent. Prove injectivity via compact tests, without assuming smooth density in H1. Compactness of the resolvent still requires compactness of the inclusion.
8. For a compact inclusion, use the compact self-adjoint theorem and derive an ordered basis with multiplicities. Lift it to an orthonormal basis of the graph, proving the exact energy series and converse form-domain characterization. Prove min–max by dimension counting.
9. Define the L2 spectral semigroup and its energy smoothing estimate by convergent series. The earlier interval proposition is stated using precisely these basis/form/semigroup properties; an unbounded-operator object is unnecessary for its proof. Positivity as a Hilbert quadratic form is distinct from preserving pointwise order. Only the asserted spectral properties have been proved here.
10. On an interval, the earlier AC representative estimate gives uniform boundedness and a one-half Hölder modulus. Arzelà–Ascoli proves the compact inclusion, and bounded endpoint evaluation gives the closed mixed space.
11. Instantiate the full spectral construction on the interval. ODE regularity/uniqueness gives simplicity. Absolute value plus quadratic variation proves positivity of the mixed ground state; its flux identity gives derivative positivity.
12. Instantiate the earlier uniform interval estimates with these constructed objects. The earlier interval spectral-realization prerequisite is thus discharged mathematically, while diffusion identification remains open.

## Effect on the readiness audit

| Earlier obligation | Status after this update |
|---|---|
| Exact domain weak-gradient space, uniqueness and closedness | Explicit proofs supplied from existing L2/fundamental-lemma primitives. |
| Form identity versus Showcase, including all tests, firstness and simplicity | Explicit equivalence supplied for the specific constructed form. |
| Weighted variational resolvent | Constructed using existing Riesz/adjoint; no compactness needed for its existence. |
| General ordered spectral realization | Derived assuming the actual inclusion is compact; this premise is retained explicitly. |
| Interval compactness, mixed endpoint trace, spectral realization and smoothing | Constructed and the earlier interval prerequisite discharged mathematically. |
| Higher-dimensional smooth density, trace and compactness | Still unresolved. Closedness and compact-test separation do not imply them. |
| Higher-dimensional eigenfunction/heat regularity and Markov/diffusion identification | Still unresolved. |
| Formal status | All new statements remain unverified by the Lean kernel. API composition is a proposed route, not a completed formalization. |

The no-additional-infrastructure instruction remains in force. This document does not authorize a new general PDE library: future work should compose the existing primitives for these exact problem objects. Remaining larger constructions cannot be replaced by axioms or assumptions in the final theorem. The 42-step plan includes acceptance conditions for these distinctions.

## Subsequent convex-domain update

The later [convex-domain reduction](MATHLIB_CONVEX_DOMAIN_REDUCTION.md) now proves ambient smooth density and compact inclusion on bounded convex domains, chain/truncation rules, cylinder longitudinal traces, mixed compact realization and a.e. heat order properties. Its application corollary discharges the domain density premises in the actual core and barrel arguments. The core mixed eigenvalue comparison no longer requires strict positivity or generic mixed smooth density. Earlier unresolved-status descriptions in this note are historical; curved-boundary estimates, reflection/regularity and diffusion construction/identification remain unresolved. None of the new compositions has been Lean-checked.

## Subsequent boundary and parity update

MATHLIB_BOUNDARY_REDUCTION.md supplies later mathematical proofs of a.e. lowest-ground-state positivity/simplicity, cylinder gluing/parity and the parameterized barrel outer trace, mixed gap and comparison. CURRENT_PROOF_PATH.md gives the exact scope of these replacements; broader or pointwise claims remain separate. These later deductions supersede corresponding missing-specialization descriptions above. No Lean code or scaffold was written.
