# Mathematical contracts for implementation

This file fixes interfaces and quantifiers. It is prose specification, not Lean code and not permission to assume its assertions.

The current implementation scope is the deterministic route in `READY_ROUTE.md`. Its explicit variational heat arguments replace the earlier reflected-process prerequisites. See `READINESS_RECHECK.md` for the second mathematical review and the remaining distinction between written preparation and kernel verification.

## The exact endpoint

Preserve HotSpots.main in Showcase.lean. For each real η > 0, return a natural d₀ such that every natural d ≥ d₀ admits an actual nonempty bounded open convex K in HotSpots.Space d, a positive eigenvalue μ₁, and a real function u on the ambient space satisfying the existing simple-first weak Neumann predicate and continuity on closure K, with HS(K,u) > sqrt(exp 1) − η. The second conjunct is convergence of the existing real-supremum function C_cvx to sqrt(exp 1) at natural-number infinity.

Simplicity belongs to the constructed examples only. The set defining C_cvx includes first eigenspaces of arbitrary multiplicity. No boundary smoothness is assumed for the final domain predicate. Dimension zero need not have useful extrema: the conclusion is eventual and the construction chooses a positive threshold.

## Ambient spaces, classes and representatives

- Reuse HotSpots.Space d, the Euclidean norm and its Lebesgue measure. A plain function space with its default norm is not a substitute for EuclideanSpace.
- H¹ is the square-integrable weak-gradient notion already stated in Showcase.lean. Weak tests are unrestricted H¹ functions for a Neumann eigenfunction; mixed tests have exactly the designated zero traces.
- Simplicity is scalar proportionality almost everywhere in the restricted Lebesgue measure. Continuous representatives on a domain closure then agree pointwise there; do not use an arbitrary representative for maxima.
- Values outside the domain do not affect weak identities, but values on the closure do affect the ratio. Extension to an ambient function must preserve the chosen continuous representative.
- Product Euclidean spaces require a linear-isometry and measure/gradient transport bridge before reusing the final predicates. Do not rely on a product norm being definitionally Euclidean.

## Measures and operators

For admissible (D,V), D is nonempty bounded open convex in positive dimension; V is convex on an open convex neighborhood of closure D and Lipschitz on a neighborhood of that closure. Its boundedness and the gradient bound are indispensable in the barrel.

The weighted probability law is exp(−V) times Lebesgue measure restricted to D, divided by its strictly positive finite integral. The associated form is the integral of the inner product of weak gradients. The differential expression is −Δ + ∇V·∇, subject to the form boundary conditions. A differential expression does not construct a self-adjoint operator.

Ordinary Neumann heat has generator Δ; its full-space Gaussian comparison has coordinate variance 2t. Weighted heat has generator Δ−∇V·∇. The core's comparison OU drift is −2y; the boundary Gaussian approximation has drift −y/4. Keep these two Gaussian evolutions distinct. The selected route constructs and compares the actual variational operators without a stochastic-process identification.

π_n is the normalized Gaussian law with coordinate variance 1/2 conditioned on B_n. Integrals of q_n over B_n against a free product Gaussian are unnormalized restrictions. Never silently replace one by the other.

## Spectral witnesses and noncircular data

For every constructed eigenpair, obtain existence from actual available domain theory, then establish firstness, simplicity, sign, continuity and normalization. A record containing these proofs can package already proved data; it cannot replace proving that any such record exists.

Admissible potential shifts by constants preserve weighted probability laws, forms, eigenfunctions and ratios. Choose such shifts at fixed finite parameters and account for them explicitly.

Do not convert a verified explicit ODE solution into a first mixed eigenfunction without its spectral-ordering/positivity bridge. Do not infer eventual simplicity merely from convergence of one selected eigenfunction; use a spectral separation or two-orthonormal-functions contradiction.

## Normalizations

The core and wings are odd in the longitudinal coordinate, positive on the positive half, and normalized by positive global maximum one. Consequently their absolute supremum is one. Prove the global normalization estimates before claiming Gaussian hot averages tend to one.

For the barrel spectral compactness stage, normalize both the base eigenfunction and the varying-dimensional eigenfunctions in their respective probability L² norms and choose signs by positive correlation on the fixed base. After uniform convergence, rescale the base by its positive maximum for the ratio. A positive scaling preserves HS; a sign reversal need not.

HS uses signed pointwise maxima. Norm bounds in barriers use the absolute supremum. Establish positivity of the denominator before division and boundedness of the ratio set before using the real supremum as an upper bound.

## Fixed parameters and error quantifiers

The radial one-dimensional Poincaré lemma requires g to be locally absolutely continuous on (0,1], with finite L² norm and finite stated weighted derivative energy. For a weak Sobolev function, prove that it has this representative before using the lemma. An a.e. classical derivative alone is insufficient: a Cantor staircase has derivative zero a.e. and positive variance. The generated blueprint now states the stronger regularity explicitly; the preserved paper source retains its older wording.

Use n,p in the natural numbers with the required positive thresholds; use m,ℓ as positive real parameters. The choice order is

    (T,δ) → α_* → detector/cutoffs → τ → b → derivative constants → D_*
          → fixed logarithmic-time constants → n → m → C_m,β_m → ℓ → p.

Choose T in (1/4,1/(2λ₀)) and δ in (0,min(T,1/4)). The number α_* can be fixed earlier; the detector f depends on δ. The persistence time τ must not depend on b. Constants used for logarithmic times must not depend on n. Heat regularization introduces a separate fixed positive time: hold it fixed while p tends to infinity, then remove it, as specified below.

For a uniform n-error, express: for every ε > 0, there is N such that for every integer n ≥ N and every displayed start point/time/clipping parameter, the asserted error is at most ε. Do not change this to a separate N for each start point.

An m-error fixes n first. An ℓ-error fixes n and m first. A p-error fixes the entire finite base first. The nested order is lim_n lim_m lim_ℓ, with ℓ evaluated first; a diagonal simultaneous limit is not supplied by the argument.

The selected boundary-detector estimates are uniform heat bounds for each choice of time and clip. The selected hot estimate uses the Gaussian pairing and Duhamel bound at a logarithmic time; its exponentially small exceptional mass absorbs the polynomial reaction factor. Neither estimate requires a path to remain in a hot or cold region for an entire time interval. Whole-path concentration belongs only to the retained stochastic alternative and is not a prerequisite for this implementation.

## Finite weighted-base interface

For every admissible T,δ and every ε > 0, return:

- A positive natural base dimension k, an actual domain D in dimension k and an admissible convex Lipschitz-neighborhood potential V.
- An actual continuous real first eigenfunction φ with simple positive eigenvalue λ, positive maximum one, |λ−λ₀| < ε and 2λT < 1.
- The strict inequality R_T(D,V,φ) > exp(λ₀(T−δ)) − ε.

Here R_T is the maximum of H(t,x)=exp(λt)P_t^Dφ(x) on closure D × [0,T], divided by max(1, the maximum on boundary D × [0,T]). Return positivity, continuity and compact-extremum witnesses with the data. The finite domain is chosen once and is independent of p.

## Finite barrel interface

Given such a fixed base and ε > 0, return a natural p₀ ≥ 2 so that for every integer p ≥ p₀, the explicit radius

    R_p(x) = sqrt(2Tp) (1−V(x)/p)

is positive and its ball subgraph K_p in dimension k+p is an actual bounded open convex domain with a continuous eigenfunction at a simple first positive unweighted eigenvalue and

    HS(K_p,u_p) > R_T(D,V,φ) − ε.

The outer graph has |w|=R_p(x); the vertical boundary has x in boundary D. Their union is the entire boundary. Centers w=0 over interior base points are interior. Use the fixed pullback (x,s) ↦ (x,R_p(x)s e₁) and the limiting time T(1−s²) for uniform convergence; functions on changing spaces do not converge in a common sup norm without such a map.

## Selected upper bound

Implement the explicit Gaussian upper argument in `MATHLIB_GAUSSIAN_UPPER.md` and the selected proof route. It supplies limsup C_cvx ≤ sqrt(exp 1), a fixed eventual boundedness tail, and the required domain/eigenfunction hypotheses. The separate ratio-basics construction supplies nonemptiness. Use only the upper corollary's unconditional conclusions before the lower construction; its lower-dependent final implication cannot be a premise of that construction. The cited research theorem remains mathematical background, not a Mathlib import or an additional unproved assumption.

## Final finite accuracy and completion

Allocate η/3 to time selection, η/3 to the finite weighted base and η/3 to the barrel. Set d₀=k+p₀ and p=d−k; establish p≥p₀ and k+p=d before transporting the constructed domain.

The final theorem must have exactly the original target type with no additional analytic assumptions. Intermediate abstract arithmetic lemmas may assume finite-accuracy interfaces, but count them only as conditional lemmas until those interfaces have been proved for the actual construction.
