# Historical blockers and verification obligations

The current mathematical preparation is complete; read READY_ROUTE.md and READINESS_AUDIT.md first. The original broad input statements below are preserved as historical obligations. Their required specializations are now explicitly constructed or replaced in the selected analytic route. Unproved stochastic and optional Poisson alternatives are excluded from that route. No Lean completion is claimed.

These entries are explicit proof obligations, not assumed facts. Under the no-new-infrastructure constraint, search for an exact existing result before doing dependent implementation. A new general analytic library is outside scope. These entries retain the original obligation text; the later supplement links record subsequent mathematical progress, with explicit remaining prerequisites.

## input:sobolev — Sobolev forms on domains

Status: A. Proposed location: HotSpots/Foundations/DomainSobolev.lean.

The following are needed on bounded convex domains and their indicated
mixed faces: a Hilbert space $H^1(D)$ of weak-gradient classes; uniqueness of
weak gradients; density and chain rules, including negative parts;
bounded boundary traces; compact inclusion in $L^2(D)$; weak compactness
of bounded $H^1$ sequences; weak lower semicontinuity of energy;
integration by parts with mixed traces; and the coordinate and fiber
integration rules used below. Positive weights bounded above and below
give equivalent norms. These statements must cover products with corners
and barrels with positive Lipschitz radius.

Later detailed arguments: `lem:weak-test-functionals`, `lem:weak-gradient-unique`, `prop:weak-gradient-hilbert`, `lem:weak-gradient-weighted`, `lem:smooth-weak-gradient`, `lem:zero-gradient-constant`, `lem:convex-inner-buffer`, `lem:affine-l2-continuity`, `lem:weak-affine-pullback`, `lem:local-l2-mollification`, `thm:convex-smooth-density`, `lem:convex-cell-poincare`, `thm:convex-compact-inclusion`, `lem:bounded-c1-chain`, `lem:level-set-truncations`, `lem:cylinder-slices-explicit`, `prop:cylinder-endpoint-trace`, `cor:cylinder-mixed-realization`, `cor:convex-density-discharge`, `lem:smooth-multiplier-explicit`, `lem:cylinder-gluing-explicit`, `prop:cylinder-parity-explicit`, `lem:barrel-ray-slices`, `prop:barrel-outer-trace-explicit`, `lem:c1-multiplier-explicit`, `lem:cylinder-entrance-zero`, `lem:convex-local-volume`, `lem:convex-voronoi-cells`, `prop:convex-averaging-nash`, `thm:convex-nash-explicit`, `prop:bounded-gradient-representative`, `lem:fixed-domain-uniform-upgrade`, `lem:compact-interior-approximation`, `lem:weighted-local-green`, `lem:dirichlet-graph-explicit`, `lem:continuous-zero-dirichlet`, `lem:dirichlet-order-ideal`, `lem:local-weak-difference-quotients`, `lem:finite-box-extension-embedding`, `lem:barrel-outer-zero-extension`. See [the proof supplement](proofs/detailed_proofs.tex) and its explicit prerequisites; these are not formal-completion markers.

## input:spectral — Spectral realization and principal eigenfunctions

Status: A. Proposed location: HotSpots/Foundations/NeumannSpectrum.lean.

The weighted forms have compact resolvent and a complete spectral
resolution. Their ordered eigenvalues obey min--max, with multiplicity.
The zero Neumann eigenspace on a connected domain consists of constants;
the first positive eigenvalue is the infimum of the Rayleigh quotient over
nonzero mean-zero functions. A connected mixed problem with a nontrivial
Dirichlet face has a positive, simple ground state. Reflection-invariant
forms split into even and odd sectors; odd reflection of a half-domain
mixed eigenfunction realizes the corresponding full-domain eigenfunction.
These are statements about the weak formulation in Definition~\ref{def:domain}.

Later detailed arguments: `lem:weak-eigen-identities`, `prop:neumann-resolvent`, `thm:compact-form-spectrum`, `prop:interval-spectral-realization`, `thm:convex-compact-inclusion`, `cor:convex-neumann-realization`, `cor:cylinder-mixed-realization`, `lem:form-ground-nonnegative`, `lem:log-energy-explicit`, `prop:ground-positive-ae`, `thm:lowest-simple-explicit`, `lem:cylinder-gluing-explicit`, `prop:cylinder-parity-explicit`, `lem:parity-eigen-explicit`, `cor:barrel-mixed-realization-explicit`, `cor:eigenfunction-essential-bound`, `lem:exponential-ball-barrier`, `prop:positive-ball-propagation`, `thm:continuous-weak-strong-minimum`, `cor:ground-pointwise-bridge`, `lem:dirichlet-graph-explicit`, `prop:dirichlet-first-explicit`, `prop:dirichlet-poisson-inverse`. See [the proof supplement](proofs/detailed_proofs.tex) and its explicit prerequisites; these are not formal-completion markers.

## lem:baseline — Baseline mixed spectral data

Status: V. Proposed location: HotSpots/Core/IntervalSpectrum.lean.

Supply the one-dimensional regularity and boundary identification
linking the explicit ODE solution to the weak mixed eigenproblem.
The positivity characterization must be available before using it.

Later detailed arguments: `lem:interval-classical`, `lem:interval-regularity`, `prop:interval-uniform`, `lem:interval-compactness-explicit`, `prop:interval-spectral-realization`, `cor:interval-spectral-discharge`. See [the proof supplement](proofs/detailed_proofs.tex) and its explicit prerequisites; these are not formal-completion markers.

## input:heat — Heat theory, boundary calculus, and approximation

Status: A. Proposed location: HotSpots/Foundations/NeumannHeat.lean.

Construct the ordinary, weighted, and mixed heat semigroups. Establish
positivity, sup-norm contraction, preservation of constants in the Neumann
case, the eigenfunction identity, and product factorization. Ordinary heat
is strongly continuous on $C(\overline D)$ and jointly continuous down to
time zero. For $\eps>0$ and bounded time intervals, $P_{t+\eps}^D f$ has
bounded time derivatives through order two and the spatial weak regularity
needed for its heat equation and Neumann boundary condition.
For smooth convex data establish the weighted Bochner identity and
parabolic maximum principle with the convex boundary sign.
Extend the resulting gradient estimate to the admissible convex Lipschitz
potentials and convex domains used here by an independently justified
form/semigroup approximation, including boundary representatives.
This foundational approximation must not assume the later eigenfunction
stability result, Lemma~\ref{lem:weight-stability}.

Later detailed arguments: `lem:spectral-heat-explicit`, `cor:convex-neumann-realization`, `cor:cylinder-mixed-realization`, `prop:resolvent-order-explicit`, `cor:heat-order-explicit`, `lem:convex-local-volume`, `lem:convex-voronoi-cells`, `prop:convex-averaging-nash`, `thm:convex-nash-explicit`, `lem:heat-l1-explicit`, `lem:heat-energy-derivative`, `lem:nash-scalar-decay`, `prop:heat-one-two-explicit`, `prop:heat-two-infinity-explicit`, `cor:eigenfunction-essential-bound`, `prop:bounded-gradient-representative`, `lem:hilbert-weak-subsequence`, `prop:inner-domain-resolvent`, `lem:weight-resolvent-bound`, `lem:uniform-euler-heat`, `thm:actual-heat-stability`, `lem:smooth-convex-potential`, `lem:smooth-convex-exhaustion`, `lem:inner-lipschitz-limit`, `lem:convex-parabolic-comparison`, `lem:smooth-neumann-bernstein`, `cor:gradient-smooth-reduction`, `lem:dirichlet-heat-order`, `lem:spectral-heat-time-derivative`, `lem:positive-part-square-derivative`, `lem:local-weak-difference-quotients`, `lem:finite-box-extension-embedding`, `lem:neumann-boundary-h2`, `prop:neumann-elliptic-finite-regularity`, `thm:actual-neumann-finite-smooth-realization`, `cor:actual-neumann-gradient-discharge`, `lem:neumann-quadratic-moment`, `cor:neumann-continuous-heat-discharge`, `lem:neumann-two-point-contraction`. See [the proof supplement](proofs/detailed_proofs.tex) and its explicit prerequisites; these are not formal-completion markers.

## lem:interval — Uniform interval perturbation and gap

Status: V. Proposed location: HotSpots/Core/IntervalSpectrum.lean.

Prove the spectral ordering in the last explicit formula and
the uniform smoothing constant. These cannot be inferred solely from
pointwise convergence of each eigenvalue.

Later detailed arguments: `lem:interval-classical`, `lem:interval-regularity`, `lem:weight-minmax`, `prop:interval-uniform`, `lem:spectral-heat-explicit`, `lem:interval-compactness-explicit`, `prop:interval-spectral-realization`, `cor:interval-spectral-discharge`. See [the proof supplement](proofs/detailed_proofs.tex) and its explicit prerequisites; these are not formal-completion markers.

## lem:core-variance — Conditional and marginal variance estimates

Status: V. Proposed location: HotSpots/Core/SpectralGap.lean.

Justify differentiation of conditional integrals, the
weak-gradient formula for general $H^1$ functions, and extension of the
Poincar\'e bounds to the nonsmooth potentials at hand.

Later detailed arguments: `lem:conditional-kernel`, `prop:conditional-weak`, `prop:core-variance-explicit`, `cor:convex-density-discharge`, `lem:interval-curvature-gap`, `lem:gaussian-radial-gap`, `lem:gaussian-radial-moment`, `prop:gaussian-ball-gap`, `lem:c1-multiplier-explicit`, `prop:small-log-gradient-gap`, `prop:core-marginal-direct`, `cor:core-variance-rate`. See [the proof supplement](proofs/detailed_proofs.tex) and its explicit prerequisites; these are not formal-completion markers.

## lem:wing-upper — Upper eigenvalue bound from core test functions

Status: V. Proposed location: HotSpots/Wings/Confinement.lean.

Prove admissibility across the interfaces and estimate the
transverse trace energy under the varying weights.

Later detailed arguments: `prop:wing-spectrum`, `lem:wing-gaussian-tail`, `lem:wing-odd-rayleigh`. See [the proof supplement](proofs/detailed_proofs.tex) and its explicit prerequisites; these are not formal-completion markers.

## lem:wing-sup — Wing barrier and transition-layer absorption

Status: V. Proposed location: HotSpots/Wings/Confinement.lean.

Implement the weak facewise supersolution test on the product
domain and verify the comparison applies to both signs. Keep $n,m,L$
fixed when absorbing the transition-layer term.

Later detailed arguments: `prop:wing-bound`, `lem:cylinder-entrance-zero`, `prop:wing-comparison-explicit`, `lem:wing-barrier-explicit`, `cor:core-wing-pointwise-discharge`. See [the proof supplement](proofs/detailed_proofs.tex) and its explicit prerequisites; these are not formal-completion markers.

## prop:wing-spectrum — Spectral convergence and eventual simplicity

Status: V. Proposed location: HotSpots/Wings/SpectralLimit.lean.

Prove the compactness and changing-measure limits for norms,
means, and inner products, including both-eigenfunction subsequences in
the simplicity argument. Small wing mass alone does not exclude wing modes.

Later detailed arguments: `prop:wing-spectrum`, `lem:wing-gaussian-tail`, `prop:wing-mass-energy`, `lem:wing-odd-rayleigh`, `prop:wing-core-compactness`, `thm:wing-spectral-l2`, `cor:wing-simple-odd`, `lem:fixed-domain-uniform-upgrade`, `cor:ground-pointwise-bridge`, `cor:odd-eigenfunction-normalization`, `cor:core-wing-pointwise-discharge`. See [the proof supplement](proofs/detailed_proofs.tex) and its explicit prerequisites; these are not formal-completion markers.

## lem:wing-transport — Distributional transport limit

Status: V. Proposed location: HotSpots/Wings/Transport.lean.

Derive the Lebesgue-distribution equation from the weighted
weak form and justify the passage of the drift term to the limit.

Later detailed arguments: `prop:transport`, `cor:actual-wing-profile`. See [the proof supplement](proofs/detailed_proofs.tex) and its explicit prerequisites; these are not formal-completion markers.

## input:transport — Weak transport and characteristics

Status: A. Proposed location: HotSpots/Foundations/WeakTransport.lean.

Let $B$ be a ball and $g$ have Lipschitz gradient on its closure; let $r>0$
be Lipschitz there. For the transport equation
$\partial_z F+(z/m^2)(\nabla g/r)\cdot\nabla_yF=0$, a Lipschitz
distributional solution with continuous trace at $z=0$ is represented by
the backward characteristic flow, provided those backward characteristics
remain in $\overline B$. Prove existence, uniqueness, trace identification,
and equality everywhere for the continuous representatives. This input
includes the weak PDE-to-characteristic step, beyond ordinary ODE uniqueness.

Later detailed arguments: `lem:transport-commutator`, `prop:characteristics-explicit`, `lem:bounded-flow-construction`, `cor:actual-wing-profile`. See [the proof supplement](proofs/detailed_proofs.tex) and its explicit prerequisites; these are not formal-completion markers.

## input:diffusion — Reflected and killed diffusions

Status: A. Proposed location: HotSpots/Foundations/ReflectedDiffusion.lean.

Construct the reflected diffusions for generator
$\Delta-\nabla U\cdot\nabla$ on the balls and cylinders below, and the version
killed on $x=0$. Establish strong Markov and synchronous coupling properties,
agreement before leaving a region where coefficients agree, and their
identification with the heat semigroups in Input~\ref{input:heat}.
For an eigenfunction $u$,
\[
 u(z)=e^{\lambda t}\E_z[u(Z_t);\,t<\tau_{\rm kill}].
\]
The outward reflection convention is
$\dd Z_t=\sqrt2\,\dd W_t-\nabla U(Z_t)\dd t-\nu(Z_t)\dd L_t$.
Include nonsmooth convex potentials through a specified weak/approximation
construction; writing this stochastic equation alone is insufficient.

Later detailed arguments: `lem:analytic-mixed-comparison`. See [the proof supplement](proofs/detailed_proofs.tex) and its explicit prerequisites; these are not formal-completion markers.

## input:stochastic — Stochastic calculus and Gaussian path estimates

Status: A. Proposed location: HotSpots/Foundations/StochasticCalculus.lean.

Supply the continuous-time stochastic integral, It\^o formula (also for the
$C^{1,1}$ statistics below), quadratic variation, stopped It\^o isometry,
continuous-time $L^2$ martingale maximal inequality, justified stopping
and removal of localization, and Gaussian Brownian increment estimates.
Free Gaussian product laws and their exponential-moment bounds are also
used. Discrete-time optional stopping is not a substitute for these inputs.

Later detailed arguments: `prop:analytic-core-normalization`, `prop:analytic-cold-bound`, `lem:analytic-boundary-detector`, `lem:analytic-interior-gaussian`, `prop:analytic-wing-heat`. See [the proof supplement](proofs/detailed_proofs.tex) and its explicit prerequisites; these are not formal-completion markers.

## lem:hot-paths — Logarithmic-time concentration

Status: V. Proposed location: HotSpots/Core/PathConcentration.lean.

Give a quantitative between-grid-point maximal increment
bound and a stopped-radius exit argument. Fixed-time concentration alone
does not prove this lemma. Reflection destroys coordinate independence;
independence may be used only for the free comparison process.

Later detailed arguments: `prop:hot`, `lem:analytic-gaussian-pairing`. See [the proof supplement](proofs/detailed_proofs.tex) and its explicit prerequisites; these are not formal-completion markers.

## lem:actual-hot — Uniform entry into hot paths

Status: V. Proposed location: HotSpots/Core/Normalization.lean.

Construct the joint coupling and specify its continuation
after killing. This is a uniform-over-starts estimate, not an estimate
only for a stationary actual process.

Later detailed arguments: `lem:coupling-explicit`, `prop:actual-hot-explicit`, `prop:analytic-core-normalization`. See [the proof supplement](proofs/detailed_proofs.tex) and its explicit prerequisites; these are not formal-completion markers.

## lem:boundary-ou — Uniform comparison with a free Gaussian process

Status: V. Proposed location: HotSpots/Core/BoundaryHeat.lean.

Prove a uniform moment bound sufficient to remove the
regulator localization. Convergence in probability of the regulator
alone does not imply the displayed mean-square conclusion.

Later detailed arguments: `prop:boundary-ou`. See [the proof supplement](proofs/detailed_proofs.tex) and its explicit prerequisites; these are not formal-completion markers.

## lem:cold-persistence — Cold persistence with time chosen before amplitude

Status: V. Proposed location: HotSpots/Core/ColdBound.lean.

Derive the regulator bound for the inward OU drift and the
stopped $C^{1,1}$ It\^o estimates, including starts on the boundary.
The ordinary-heat regulator equality cannot be reused unchanged.

Later detailed arguments: `prop:cold`, `prop:analytic-cold-bound`. See [the proof supplement](proofs/detailed_proofs.tex) and its explicit prerequisites; these are not formal-completion markers.

## input:sphere — Spherical averaging and gap

Status: A. Proposed location: HotSpots/Foundations/SphereGap.lean.

For $p\ge2$, the unit sphere $S^{p-1}$ has Poincar\'e constant
$1/(p-1)$. Spherical averaging in the fiber of a rotationally invariant
domain defines an orthogonal projection in $L^2$, preserves the Neumann
form domain, and splits its energy orthogonally into radial and
spherical-mean-zero parts. Polar integration and the required Sobolev
coordinate transformations are valid.

Later detailed arguments: `lem:polar-probability`, `lem:sphere-homogeneous`, `prop:sphere-gap-explicit`, `prop:spherical-projection-explicit`, `cor:convex-density-discharge`. See [the proof supplement](proofs/detailed_proofs.tex) and its explicit prerequisites; these are not formal-completion markers.

## prop:barrel-spectrum — Barrel spectral limit and simplicity

Status: V. Proposed location: HotSpots/Barrel/RadialSpectrum.lean.

Give the simultaneous subsequence and energy lower-semicontinuity
argument with changing marginal weights. The radiality statement and
orthogonality preservation must precede the simplicity conclusion.

Later detailed arguments: `prop:barrel-spectrum`, `lem:angular-exclusion-explicit`, `lem:radial-density-estimates`, `cor:actual-barrel-spectral-discharge`. See [the proof supplement](proofs/detailed_proofs.tex) and its explicit prerequisites; these are not formal-completion markers.

## bridge:euclidean — Transport through the Euclidean product identification

Status: V. Proposed location: HotSpots/Assembly/ShowcaseBridge.lean.

For $k,p\ge1$, use the canonical linear isometry $\R^k\times\R^p\simeq\R^{k+p}$ with Euclidean product norm. Show that it transports the actual domain predicate, restricted Lebesgue integrals, the weak-gradient and Neumann eigenfunction predicates, firstness, almost-everywhere simplicity, closure continuity, and signed ratio.

Later detailed arguments: `lem:isometry`. See [the proof supplement](proofs/detailed_proofs.tex) and its explicit prerequisites; these are not formal-completion markers.

## input:ratio-basics — Boundary positivity and nonempty ratio sets

Status: A. Proposed location: HotSpots/Foundations/EigenfunctionBoundary.lean.

For every positive dimension, every continuous first positive Neumann
eigenfunction on a domain in the stated class has
$\max_{\partial K}u>0$. The set of ratios in that dimension is nonempty.
Provide the boundary-positivity theorem and an explicit domain/eigenfunction
example in the weak formulation of Definition~\ref{def:domain}.
The positivity of the interior maximum, proved by mean zero, does not
by itself establish positivity of the boundary maximum.

Later detailed arguments: `lem:dirichlet-graph-explicit`, `lem:continuous-zero-dirichlet`, `prop:dirichlet-first-explicit`, `lem:plane-wave-green`, `lem:finite-plane-wave-independence`, `thm:first-neumann-strict-dirichlet`, `thm:first-frontier-signs`, `lem:interval-first-cosine`, `lem:cube-variance-explicit`, `prop:cube-ratio-one`, `cor:ratio-basics-discharge`. See [the proof supplement](proofs/detailed_proofs.tex) and its explicit prerequisites; these are not formal-completion markers.

## input:upper — External upper bound

Status: E. Proposed location: HotSpots/External/HotSpotsUpperBound.lean.

For every positive dimension the set of convex hot-spots ratios is
bounded above, and
$\limsup_{d\to\infty}C_d^{\rm cvx}\le\sqrt e$.
The asymptotic bound is imported from the general-domain result of
de Dios Pont--Hsu--Taylor \cite{DDHT}, Theorem 1.4 and Corollary 1.6,
by restricting the admissible domains. Boundary regularity and
representative hypotheses must be matched to the class here.
The ratio-set facts in Input~\ref{input:ratio-basics} are separate
from this imported asymptotic bound.

Later detailed arguments: `lem:dirichlet-order-ideal`, `prop:dirichlet-poisson-inverse`, `prop:subcritical-dirichlet-solution`, `prop:neumann-dirichlet-majorant`, `lem:volume-inertia-bound`, `lem:ball-dirichlet-coercivity`, `lem:ball-exponential-majorant`, `lem:ball-poisson-polynomials`, `lem:tail-order-l2-limit`, `lem:upper-barrier-asymptotic`, `cor:upper-talenti-reduction`, `lem:dirichlet-heat-order`, `lem:spectral-heat-time-derivative`, `lem:positive-part-square-derivative`, `lem:gaussian-domain-integral`, `prop:dirichlet-gaussian-domination`, `lem:gaussian-volume-concentration`, `lem:dirichlet-heat-block-bound`, `prop:dirichlet-heat-resolvent-integral`, `prop:subcritical-bound-from-heat`, `thm:convex-upper-gaussian`, `cor:upper-gaussian-discharge`. See [the proof supplement](proofs/detailed_proofs.tex) and its explicit prerequisites; these are not formal-completion markers.

## bridge:showcase — Bridge the form-theoretic eigenpair to the existing weak predicates

Status: A. Proposed location: HotSpots/Assembly/ShowcaseBridge.lean.

For the unweighted domains constructed in the paper, prove equivalence between the realized Neumann form eigenspace and the ambient weak-gradient eigenfunction predicate in \texttt{Showcase.lean}. Use it in both directions to transfer positivity and minimality of the eigenvalue and one-dimensionality of its eigenspace to the exact first/simple predicates. Produce the chosen continuous ambient representative.

Later detailed arguments: `lem:weak-eigen-identities`, `prop:weak-eigen-bridge`, `prop:neumann-resolvent`, `thm:compact-form-spectrum`, `cor:convex-neumann-realization`. See [the proof supplement](proofs/detailed_proofs.tex) and its explicit prerequisites; these are not formal-completion markers.

## lem:weight-stability — Fixed-domain convex weight stability

Status: V. Proposed location: HotSpots/Analysis/FixedWeightStability.lean.

Prove convergence of the forms and eigenfunctions with their
sign choices, using the independently established nonsmooth gradient
estimate. Do not use this lemma to justify that estimate's own extension.

Later detailed arguments: `lem:weight-resolvent-bound`, `thm:actual-heat-stability`, `lem:smooth-convex-potential`. See [the proof supplement](proofs/detailed_proofs.tex) and its explicit prerequisites; these are not formal-completion markers.

## lem:smoothing — Optional smoothing after every parameter is fixed

Status: V. Proposed location: HotSpots/Analysis/FixedWeightStability.lean.

Supply convolution regularity and domain-of-definition
details. This smooths the potential on a fixed domain; it does not
smooth the domain or remove the need for corner-compatible Neumann
theory. No dimension-uniform smoothing is asserted or needed.

## Evidence and limits

Pinned Mathlib: db584cd6d46c92f209a44c0f1c829460d327499d; Lean 4.33.0. The earlier audit compiled 28 positive API checks and inspected the pinned source. Upstream 80cbd0498ab39e21d24d6730b3f932cec672a702 was source-inspected, not built. See ../verification/tex-proof-audit/findings.md and dependency-ledger.csv. The blueprint build does not repeat or expand those Lean library checks.

Generic compact self-adjoint spectral theory, Gaussian MGFs, ODE uniqueness, and whole-space Sobolev results do exist. They do not themselves provide the missing domain Neumann, trace, reflected stochastic, or weak-transport interfaces.

## Later local reductions

Read PROOF_EXPANSIONS.md and AUTOFORMALIZATION_STEPS.md for the current local proofs. The interval, conditional-kernel, coupling and ball-characteristic deductions now have longer arguments. MATHLIB_LOCAL_ANALYSIS.md records their focused source checks. MATHLIB_SPHERICAL_REDUCTION.md records the existing polar-coordinate measure theorem and Gaussian APIs. The exact spherical gap, angular projection, angular exclusion and radial-coordinate density passage are now proved in the supplement relative to their explicitly named prerequisites. MATHLIB_WEAK_FORM_REDUCTION.md records the exact weak-gradient graph, Riesz resolvent and compact spectral construction. The earlier interval spectral prerequisite is now discharged mathematically by the explicit interval compactness and realization proofs. MATHLIB_CONVEX_DOMAIN_REDUCTION.md now supplies convex smooth density/compactness, truncations, cylinder endpoint traces and a.e. heat order. The core mixed eigenvalue comparison now uses those constructions and a nonnegative ground state. MATHLIB_BOUNDARY_REDUCTION.md supplies parameterized barrel traces, the mixed gap/comparison, cylinder parity and a.e. lowest-ground-state simplicity. MATHLIB_MARGINAL_REDUCTION.md supplies the actual core marginal/variance bounds, cutoff, convexity, exceptional mass and a.e. core spectral separation. The original general sharp marginal-gap edge is replaced for this application by the specific Gaussian-ball proof; read CURRENT_PROOF_PATH.md. MATHLIB_WING_REDUCTION.md supplies the compact-minimum extension, actual weak wing comparison and mass-energy spectral confinement. Eigenvalue convergence and eventual wing simplicity/oddness no longer require a pointwise gradient estimate, but uniform convergence still does. MATHLIB_NASH_REDUCTION.md supplies essential heat/eigenfunction bounds and the exact representative/uniform-limit bridges under gradient bounds. MATHLIB_POINTWISE_REDUCTION.md proves interior positivity under continuity and the odd maximum normalization under a finite gradient bound. MATHLIB_HEAT_APPROXIMATION.md supplies noncircular full-Neumann domain/weight heat convergence, explicit smooth convex approximations, direct comparison and the smooth Bernstein calculation. The actual sharp gradient theorem still requires its explicitly stated smooth-heat realization premise; diffusion identification also remains unresolved. MATHLIB_RATIO_BASICS.md now proves positive signed frontier maxima and nonempty ratio sets in every positive dimension, using the closure continuity already required in Showcase. MATHLIB_UPPER_REDUCTION.md supplies the actual weak majorant, elementary volume eigenvalue estimate, ball coercivity, polynomial iteration, exponential barrier and scalar asymptotics. Its eventual upper-bound reduction still needs the explicitly stated Poisson superlevel comparison (P); that premise is unproved and may not become an axiom. MATHLIB_GAUSSIAN_UPPER.md subsequently proves the actual Gaussian domination, one-time heat concentration, finite heat-integral bound and required eventual upper estimate. The earlier Poisson premise is now an optional unused alternative; it is not a blocker for the exact main upper conclusion. Pointwise boundary/heat estimates and reflected stochastic constructions remain substantial unresolved interfaces. No new Lean implementation or proof status is implied.
