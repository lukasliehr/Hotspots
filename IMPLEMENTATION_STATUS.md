# Formalization status

Paused at the user’s request on 9 September 2026. See
[CONTINUATION_HANDOFF.md](CONTINUATION_HANDOFF.md) for the local pause snapshot
and unfinished unit 126. Its 23 new modules are outside the saved full-audit
inventory; one has known build errors and one is unchecked. Verified coverage
remains the checkpoint-125 result below.

Formal implementation began on 7 September 2026. The original handoff is
preserved in Git commit `fcc72de`. The source of mathematical obligations is
still `blueprint/proofs/detailed_proofs.tex` and its selected `ready-route.json`.

The original definitions have moved, unchanged, to `HotSpots/Definitions.lean`.
`Showcase.lean` imports the support library and retains the exact original
theorem type. **Its final proof is still the original `sorry`.**

## Implemented foundations

The current checked coverage is **125 of 204 selected proof units (61.3%)**.
This counts complete required conclusions, not helper declarations, time, or
proof difficulty. The semantic mapping is recorded in
`verification/formalization/route-progress.json`; unlisted units are not yet
covered. Run `python3 verification/formalization/progress.py` to report the
count after verifying that the saved remote audit matches the current sources.
The script checks the bookkeeping; it does not prove the semantic mapping.

The support library contains actual proofs of:

- Every finite-order weighted Neumann elliptic estimate is now constructed
  from the actual all-tests equation, with both the H^(m+2) source estimate
  and the H^(2r) finite spectral-power estimate. Tangential differentiation,
  normal recovery, actual smooth charts, compact ellipticity and finite
  partition assembly prove the global result. The positive smooth weight
  need only be defined on a neighborhood of the closure. This completes
  `prop:neumann-elliptic-finite-regularity`, audited in 67 new modules.

- The full-test boundary H2 estimate is proved for general bounded C1 uniformly
  elliptic coefficients and H1 vector data. Actual cutoff quotient tests,
  discrete integration by parts and absorption construct all tangential
  second derivatives. Distributional flux isolation and the bounded C1
  reciprocal construct the normal derivative, including dimension one.
  Full boxes use every quotient direction. Both conclusions produce an
  actual order-two weak array with its original Sobolev norm estimate. This
  completes `lem:neumann-boundary-h2`, audited in 60 new modules.

- Actual finite-order half-box extensions follow from inward translation,
  mollifier density, explicit Vandermonde reflection and matching weak jets.
  Repeated coordinate FTC and compact-support Cauchy-Schwarz yield actual
  C^k representatives and uniform derivative bounds. A finite smooth partition
  assembles constructed chart extensions, with bounded linear maps from the
  actual local arrays and uniqueness on the closure. Local graph equations,
  translations and rotations supply the geometric cover. This completes
  `lem:finite-box-extension-embedding`, audited in 76 new modules.

- Finite arrays of actual distributional derivatives are complete and unique,
  commute, and agree exactly with the original H1 graph and norm at order one.
  AC slices, Fubini, Jensen and translation continuity give the exact literal
  half-box and full-box difference estimates and strong limits. Weak Hilbert
  subsequences give the converse and exhaustion patching with the same bounds.
  Actual interior mollification proves triangular weak coordinate transport;
  iteration gives bounded finite-order pullbacks and cutoff maps. Half-box H1
  tests may reach the physical flat face and extend across artificial chart
  edges after pushforward. This completes `lem:local-weak-difference-quotients`.

- The exact finite-C4 smooth heat realization premise implies the sharp
  closure Lipschitz and actual essential gradient bounds on every bounded
  convex domain with convex Lipschitz potential. The domain limit precedes
  the smooth-potential weight limit, and weak-gradient uniqueness identifies
  the actual form gradient. Actual eigenfunctions satisfy the exact
  sqrt(e*lambda) Lipschitz bound; zero eigenvalue is handled separately.
  This completes the conditional `cor:gradient-smooth-reduction`.
  The later regularity units still need to construct its explicit premise.

- Actual Neumann heat converges strongly in L2 under inner exhaustion and
  in operator norm under uniformly converging relative weights. Exact
  noncommutative telescoping and the common Euler error prove these two
  limits, with the Euler exponent fixed before each domain or weight limit.
  Scalar zero extensions and weight changes preserve the actual representatives.
  This completes `thm:actual-heat-stability`.

- Changing equivalent weights gives the exact 2*delta/(1-delta) bound
  on the resolvent value-and-gradient error for every positive step.
  The exact density residual, actual self-testing, weighted product
  Cauchy-Schwarz and the zero-error case are proved. Every transported
  resolvent power has the same sqrt((1+delta)/(1-delta)) operator bound.
  This completes `lem:weight-resolvent-bound`.

- One scalar supremum error controls every actual Neumann Euler approximation,
  independently of the domain, weight and spectrum. Logarithmic bounds on
  a compact interval and a decreasing-tail estimate prove uniform convergence
  of that error to zero. The actual Hilbert-basis coefficients give the
  operator bound for every positive step count, including the zero spectral
  mode. This completes `lem:uniform-euler-heat`.

- The supplied smooth Neumann solution satisfies the exact M/sqrt(2*t)
  gradient bound. Actual coordinate Bochner identities, convex Hessian
  nonnegativity, the differentiated boundary normal and Neumann condition,
  and the explicit comparison theorem prove the Bernstein estimate. Different
  smooth extensions on each positive time strip are allowed, and no solution
  existence is asserted. This completes `lem:smooth-neumann-bernstein`.

- The convex Neumann parabolic comparison is proved directly by the explicit
  quadratic strict barrier and compact maxima. Inward normal curves exclude
  boundary maxima; interior maxima retain the correct left time derivative
  at the terminal time. Sending epsilon to zero proves the full closed-cylinder
  bound, with one-sided endpoint derivatives. This completes
  `lem:convex-parabolic-comparison`.

- Every bounded open convex domain now has the explicit smooth convex
  exhaustion from the proof plan. Gauge smoothing and the quadratic term
  give compact containment and eventual compact inclusion. The boundary
  is exactly the regular level, and explicit tangent/normal coordinates
  and the smooth implicit function theorem give local graphs. This
  completes `lem:smooth-convex-exhaustion`.

- Actual positive-step Neumann resolvents now converge strongly under inner
  exhaustion in both value and gradient L2 norms. Separate zero extensions,
  inverse-density compact tests, every full-domain graph test, self-testing
  and uniqueness prove the full sequence limit without nestedness. This
  completes `prop:inner-domain-resolvent`.

- Weak subsequences now exist in the actual scalar/vector weighted L2 space.
  Finite rational basis combinations establish separability; Riesz and one
  fixed sequentially compact dual ball give the limit. Testing against the
  limit vector proves the norm lower bound, and weak plus norm convergence
  is strong. The actual scalar spectrum and finite coordinate basis supply
  the ambient basis, including positive gradient scaling. This completes
  `lem:hilbert-weak-subsequence`.

- Convex Lipschitz potentials now have a convex global extension and
  canonical smooth convex approximants with the same Lipschitz constant.
  The exact global error is L*epsilon and the relative exponential weight
  error is exp(L*epsilon)-1, including L=0. The compact-minimum construction
  is independent of application modules. This completes
  `lem:smooth-convex-potential`.

- Inner-domain scalar zero extensions with common Lipschitz and absolute
  bounds retain those exact bounds in their L2 limit. Common interior
  balls give pointwise Cauchy limits, bounded dominated convergence
  identifies the class, and continuity gives the unique closure extension.
  Weighted and raw fixed-domain variants complete `lem:inner-lipschitz-limit`.

- An actual essentially bounded weak gradient now gives a unique continuous
  closure representative with the exact Lipschitz bound. Localized inward
  convolutions retain the gradient bound and converge in the graph norm.
  The local volume estimate proves uniform Cauchy convergence; the scalar
  class and all equivalent-weight essential norms are identified. This
  completes `prop:bounded-gradient-representative`.

- Every locally integrable function on an open interval with zero weak
  derivative is a.e. constant. The zero-integral test primitive has its
  entire closed support inside the interval; the proof uses only localized
  integrability and the open-set fundamental lemma. This completes
  `lem:interval-zero`.

- The actual unweighted polynomial barrels now satisfy the complete spectral
  conclusion. The lifted weak test is constructed and centered, its actual
  changing variance tends to one, and its energy tends to the base value.
  The full Rayleigh bound and a single dimension threshold discharge every
  premise of spectral convergence. Every first eigenfunction is radial,
  eventual simplicity uses the original Neumann definition, and oriented
  averages converge in weighted and ordinary L2. This completes
  `cor:actual-barrel-spectral-discharge`.

- The conditional barrel spectral argument gives eigenvalue convergence,
  eventual simplicity and oriented convergence of actual radial averages
  in weighted and ordinary L2. Compact graph limits, changing pairings,
  joint subsequences and nonzero limiting correlation are proved. The
  actual polynomial family and lifted Rayleigh test remain for the next
  discharge corollary. This completes `prop:barrel-spectrum`.

- The actual radial average has its ordinary H1 weak gradient and Jensen
  bound. Compact smooth approximation proves the exact 4/p^2 radial
  variance inequality, and the exact energy identity gives the
  1/(1-Lip(R)) and 8*T/(p*(1-Lip(R))) estimates. This completes
  `lem:radial-density-estimates`.

- The actual radial pullback has its a.e. reconstruction, weighted L2 weak
  derivatives, exact norm, mean, and energy identities. Projected compact
  smooth approximants have profiles smooth in the radial variable, and all
  three profiles converge strongly. Local measure comparison closes the
  genuine weak-gradient graph away from radius zero. Both probability
  normalizations and convex density discharge are proved. This completes
  `prop:radial-pullback-explicit`.

- Every weak eigenfunction below the strict angular threshold is radial.
  Projection commutes with the full weak eigenfunction equation. For the
  actual polynomial barrels, convexity and smooth density are discharged,
  and the limsup bound gives an explicit positive eventual margin below
  (p-1)/(2*T*p). The result applies to the whole eigenspace without assuming
  simplicity. This completes `lem:angular-exclusion-explicit`.

- The actual spherical average is a bounded orthogonal L2 and H1 projection.
  Its weak gradient has the exact base and radial average components, including
  the null-axis justification. The energy contracts and splits orthogonally,
  and the remainder has the exact (p-1)/Rstar^2 gap. The general theorem retains
  its stated density premise; actual convex smooth density discharges it on
  convex barrels. Positive constant scaling and actual probability normalization
  are proved. This completes `prop:spherical-projection-explicit`.

- Actual uniform barrel volume pushes forward to the normalized polynomial
  density. The exact positive finite fiber-volume factor cancels, and both
  normalized densities satisfy the exponential comparison bounds and converge
  uniformly in ratio. The radius has the exact sqrt(2*T/p) Lipschitz factor.
  This completes `lem:weights`.

- Equality in a mean-zero Rayleigh bound gives the full weak eigenfunction
  identity for a general symmetric form, without a compact-spectrum
  assumption. The actual probability constant and mean instantiate it on
  the weighted weak graph. This completes `lem:rayleigh-equality`.

- Attained signed maxima are stable under uniform perturbations, using
  the original maxOn. A positive limiting denominator gives eventual
  positivity, quotient convergence and the explicit error estimate.
  This completes `lem:limits`.

- The actual two core variance coefficients have a common nonnegative
  error bounded by C_*/sqrt(n), with the exact fixed exponential constant
  in the written proof. This auxiliary result lies outside the selected
  204-unit route and does not increase its completion count.

- The actual radial probability satisfies the variance inequality with
  exact constant 4/p^2 for locally absolutely continuous functions and
  integrable weighted derivative energy. The finite-interval integration
  by parts retains -a^p*H(a)^2, and integrable endpoint convergence passes
  the bound to the full interval without a trace at zero. Actual AC
  representatives transfer the bound to original L2 data. This completes
  `lem:radial`.

- The actual barrel is a nonempty bounded open convex domain in the
  original Euclidean space. Its closure consists of all closed fibers over
  the closed base, and its entire boundary is exactly the union of the outer
  fiber spheres and closed fibers over the base boundary, including their
  intersection. Positive finite radius bounds and an explicit converging
  interior sequence justify the closure. This completes `lem:geometry`.

- The barrel pullback energy has the exact lower coefficient one minus the
  perturbation bound. The actual uniform-ball radial probability has density
  p*s^(p-1), mass one and mean deficit 1/(p+1). The weighted integration and
  integrability identities justify both moment calculations. This completes
  `lem:energy`.

- Convergence of the actual essential-supremum density error gives convergence
  of means, squared norms and pairings under the changing measures. The
  eventual bounds one half and three halves give actual L2 equivalence and
  boundedness transfer. Weak convergence in the actual Hilbert weak topology
  gives energy lower semicontinuity with an extended-real lower limit,
  including infinity. This completes `lem:changing`.

- Actual wing first eigenvalues are eventually simple and all first
  eigenfunctions are odd. The actual lowest mixed state supplies strict
  almost-everywhere half signs and a unique probability-unit orientation.
  Positive core correlation gives full-family strong core L2 convergence.
  An exact core-error plus wing-mass identity proves varying-probability
  L2 convergence to the measurable zero extension of the core ground.
  This completes `cor:wing-simple-odd`; it asserts no H1 regularity of the
  zero extension or uniform boundary convergence.

- Actual wing first eigenvalues converge to the actual core odd eigenvalue
  for every sufficiently large fixed dimension and admissible fixed wing
  parameters. Every sequence of probability-unit first eigenfunctions has
  a core L2 subsequence converging to one of the two signed unit odd grounds.
  Equality in the core Rayleigh inequality is proved through its spectral
  coefficients, and the real-tail convergence criterion rules out escaping
  sequences of counterexamples. No boundary regularity is assumed.
  This completes `thm:wing-spectral-l2`.

- Actual core restrictions are compact in scalar L2 for every sequence of
  bounded full probability norms and energies. Finite spectral energy sums
  recover an actual graph limit and the lower-semicontinuity bound along
  a subsequence realizing the original energy lower limit. Wing confinement
  preserves unit norm and zero mean. Two families with vanishing full inner
  products have orthogonal unit core limits on a common subsequence.
  The actual constructed shifted extension discharges all premises.
  This completes `prop:wing-core-compactness`.

- The actual first wing eigenvalues have upper limit at most the actual
  core odd eigenvalue, and are eventually bounded by that value plus one.
  Ambient smooth compact odd approximants converge in the core graph.
  Each fixed trial has zero full mean and a Rayleigh quotient converging
  to its core quotient. The core density shift is identified exactly,
  and the approximant and stiffness limits are taken successively.
  The actual shifted core extension discharges all geometric premises.
  This completes `lem:wing-odd-rayleigh`.

- Wing mass is bounded by the actual core attaching traces and axial wing
  energy, with the exact constants `K=2*C+12` and `J=C^2+12*C+2`.
  Actual AC fibers and agreeing restriction traces justify both attaching
  values. Reflection adds the two wings. The core trace estimate retains
  `2/A`, `8*A`, and the exact upper/lower weight ratio. The positive
  normalization limit converts bounded probability norms and energies into
  uniform unnormalized bounds, proving that the actual wing squared norm
  tends to zero. All conclusions hold for the constructed shifted core
  extension. This completes `prop:wing-mass-energy`.

- The weak affine barrier holds on both actual pure wings, with the exact
  positive coefficient bound two. Actual fiber integration by parts retains
  the nonnegative terminal trace term. Zero extension supplies all restricted
  eigenfunction tests; mixed comparison bounds both signs. The constructed
  reflection preserves the full weighted graph and eigenidentity and supplies
  the left wing. Every continuous full-domain representative satisfies both
  bounds on the wing closures. The actual core extension and a threshold
  independent of ell are constructed. This completes `lem:wing-barrier-explicit`.

- Mixed comparison is proved on the actual pure Gaussian wing. Continuous
  scalar compositions commute with the arbitrary-slab and weighted traces.
  A nonnegative entrance trace makes the actual negative part a zero-entrance
  test; exact energy and scalar identities and the strict gap force its norm
  to vanish. The conclusion holds for the original volume measure. The
  actual core extension is constructed, with one pure-wing threshold fixed
  before ell varies. This completes `prop:wing-comparison-explicit`.

- Zero extension through an interior cylinder face is constructed by the
  actual weak gluing theorem, for every raw weak pair with zero entrance
  trace. Both extended components vanish on the added slab and recover
  the original components on the smaller slab. The actual restricted
  weight is constructed and its measure identified. Weighted scalar norm,
  graph norm and energy are preserved exactly; pairing with every full
  graph function equals pairing with its restriction. Full weak
  eigenfunctions therefore satisfy the restricted identity against all
  zero-entrance tests, without an entrance condition on the eigenfunction.
  This completes `lem:cylinder-entrance-zero`.

- The anchored Gaussian interval gap now holds for every AC function with
  zero entrance value, with the exact coefficient ell/r and hence ell.
  The actual positive mixed ground, its linear weak test, strict positive
  pairing and retained positive terminal term prove the spectral bound.
  The variational inequality and exact interval translation cover all
  admissible functions. Actual slab traces give zero entrance values on
  almost every section; weighted Fubini and the axial component bound
  give the full cylinder energy inequality. The result is instantiated
  for the restricted actual pure-wing weight and the constructed core
  extension, with one threshold independent of ell. This completes
  `lem:wing-gaussian-gap`.

- The actual Gaussian wing densities have positive finite normalizers and
  satisfy 0<=Z_ell-Z_0<=6*volume(B_n)/sqrt(ell), with Z_ell tending to Z_0.
  The scalar tail estimate retains the exact entrance exponential factor
  and constant three. The actual bounded weights are constructed and their
  real densities and total masses are identified. Exact slab splitting
  handles the attaching interfaces, and volume-preserving reflection makes
  the wing masses equal. Fubini and the Gaussian majorant bound the right
  wing. The complete result is instantiated with the constructed shifted
  core extension. This completes `lem:wing-gaussian-tail`.

- The actual wing potential max(E,ell*height^2/(2*r_m)) is now constructed
  from the proved core extension, shifted above one on an open convex
  neighborhood of the closed wing cylinder. Its convexity, Lipschitz
  continuity, reflection symmetry and exact shifted core agreement are
  proved. The actual radial denominator lies in [1/2,1] on the larger
  ball, and an admissible positive m exists. Square completion proves
  convexity of the quadratic barrier, including its axial junctions.
  Every wing fiber is nondecreasing and bounded below by ell*z^2/2.
  A fixed positive C, independent of ell, makes both wings exactly
  quadratic on [C/sqrt(ell),sqrt(2)*m]. This completes
  `lem:wing-geometry-explicit`.

- Compact minimization constructs a finite global convex Lipschitz extension
  of the actual core potential, with its original Lipschitz constant and
  exact agreement on the closed core. It preserves the axial reflection.
  A proved additive shift bounds the extension below by one on any
  prescribed bounded set. Compactness, nonemptiness, closed-core convexity,
  symmetry and neighborhood regularity are all verified for the actual
  core in every sufficiently large dimension. This completes
  `lem:core-extension-explicit`.

- The actual core spectral package now combines convergence to the baseline,
  firstness, a.e. simplicity and an odd weighted L2-normalized eigenfunction
  with strict signs on both halves. Positive rescaling preserves the true
  eigenfunction equation and the a.e. signs. The finite K2 dimension bound
  is intersected with the spectral tail, giving convexity and Lipschitz
  continuity of the actual potential on an open convex neighborhood of the
  closed core. The complete result is instantiated with the constructed
  detector under D>K1^2/2. This completes `cor:core-spectral-discharge`.

- The actual core mixed value is eventually the simple first positive
  eigenvalue of the full Neumann form. The full exp(-V_n) weight is
  constructed and its normalized positive-half law is identified with
  the variance law. Exact invariance under weight normalization connects
  the mixed value. The centered L2 form has gap 1/max(Cx_n,Cy_n), whose
  limit min(Lambda0,2) strictly exceeds the mixed limit. Intersecting the
  dimension tails supplies every hypothesis of the general parity theorem.
  The actual constructed detector therefore has an odd eigenfunction with
  strict a.e. signs on the two halves, and the full eigenspace has dimension
  one. This completes `cor:core-parity-gap-explicit`.

- The actual measurable-drift mixed cylinder ground satisfies both exact
  bounds: lambda_epsilon <= lambda_n <= lambda_epsilon/(1-p_n). The
  lifted interval profile has its explicit weak gradient and zero left
  trace. Fiber integration by parts uses the actual mixed trace and right
  Neumann value, and all reaction terms are proved integrable. The positive
  pairing with a nonnegative actual ground gives the lower bound. Exact
  quadratic Fubini formulas, the interval energy identity and the actual
  Gaussian plateau mass give the Rayleigh upper bound. For epsilon=D/n,
  exponential exceptional mass gives an eventual exponential eigenvalue
  error and convergence to the actual baseline eigenvalue. The sequence is
  instantiated for the actual cutoff and constructed detector, with every
  measurability, range and exceptional-mass premise discharged. This
  completes `lem:core-mixed-explicit`.

- The actual core exceptional mass is bounded by (48/7)*exp(-c*n),
  with a fixed positive rate. Failure of the actual hot plateau is contained
  in three empirical deviation events, whose union has the proved uniform
  exponential bound. The actual Euclidean product Gaussian has the stated
  coordinate laws, independence and second moment n/2. Markov gives ball
  probability at least 7/8; conditioning costs at most 8/7. Its product
  density and cancellation of the normalizing constants identify the
  conditional law exactly with the existing normalized Gaussian ball law.
  The mass tends to zero and is below one eventually, including for the
  explicit detector constructed above. This completes `lem:core-mass-explicit`.

- The full quantitative detector is constructed for the actual mixtures:
  the means are exp(-t/4)*y_i and the variance is exactly
  4*(1-exp(-t/2)). Uniform positive density and derivative bounds follow
  from the proved mean-energy bound and an exponential tangent estimate.
  A normalized smooth bump strictly inside (0,a) and its reflected
  difference give a nonzero compactly supported smooth detector near 1.
  Exact clipping and change-of-variables identities give its uniformly
  positive clipped-mixture expectation. An explicit Gaussian reflection
  bound gives a uniform strictly negative Gaussian expectation throughout
  the variance interval [1/2,1]. All constants and the actual testFunction
  are defined, with no remaining mixture or expectation assumptions.
  This completes `lem:detector`.

- The actual Gaussian square exponential moment is 1/sqrt(1-v/2), bounded
  by sqrt(2) for the required variance range. The excess and any bounded
  measurable detector satisfy a common exponential absolute-moment bound.
  Transfer through their actual Gaussian laws and the completed concentration
  theorem gives uniform two-sided empirical deviation estimates, centered
  by the Gaussian expectations. The baseline mean excess is proved finite
  and strictly positive; the exact Gaussian scaling law and scalar excess
  monotonicity prove its uniform lower bound for v in [1/2,1]. This completes
  `lem:gaussstats`.

- The exponential absolute-moment hypothesis gives an explicit positive
  constant K(a,B), an integrable centered exponential, and the uniform
  log-MGF bound K*t^2 for abs(t)<=a/2. Mean integrability, abs(mean)<=B/a,
  and the uniform integrable Taylor remainder are proved directly. The
  independent-sum MGF identity and both Chernoff tails give the exact
  two-sided empirical deviation bound 2*exp(-c*n), with an explicit positive
  c(a,B,epsilon). Identical distributions are not assumed. This completes
  `lem:mgf`.

- The actual core potential a_n(y)*abs(x)+(D/n)*x^2+norm(y)^2 is even
  in x, convex and Lipschitz on (-5,5) times B(0,3*sqrt(n)), which is proved
  open, convex and to contain the closure of the core. The hypotheses use
  the exact K1,K2 constants, D>K1^2/2 and n>=5*K2. Both signed branches
  are convex by the sharp line estimates and square completion. A proved
  finite-exception monotonicity lemma combines their smooth pieces; the
  actual potential is their maximum because a_n>=2. This also handles the
  axial corner and constant transverse break coordinates. Compact convex
  bounds on each C1 branch give Lipschitz continuity. This completes
  `lem:core-convex-explicit`.

- The actual core parameter 2+(b-2)*Theta(M_n,F_n,H_n) has range [2,b],
  is C1 with a Lipschitz derivative on each bounded ball, and has the exact
  K1/sqrt(n) gradient and K2/n almost-everywhere Hessian bounds. Compact
  support and smoothness prove finiteness of the detector derivative
  suprema; the actual cutoff suprema are also finite and identified exactly.
  The assembled statistic derivative has the sharp global Lipschitz bound.
  Every affine line is smooth outside an explicit finite set, with both
  sharp directional bounds proved on its smooth pieces. Coordinates fixed
  at either breakpoint contribute zero excess and zero first and second
  derivatives. This completes `lem:core-cutoff-bounds` for every fixed
  smooth compactly supported detector. The required detector is now
  constructed in the separately completed `lem:detector`.

- The actual excess function is convex and C1, including at both breakpoints,
  with its exact three-piece derivative, sharp Lipschitz constant two,
  first-derivative growth bound, and exact second derivatives on the open
  pieces. The actual empirical averages have proved gradient and second
  partial formulas, explicit diagonal Hessians, and the sharp dimension
  bounds L/sqrt(n) and M/n. For the square and excess statistics the
  specified ball gradient bound is 4/sqrt(n), and the Hessian bound is 2/n.
  Existence of the excess Hessian is proved off the null coordinate break
  hyperplanes. Its empirical gradient is globally 2/n-Lipschitz, including
  across those hyperplanes. This completes `lem:hcalc`.

- The scalar clipping map is identified exactly with the three-piece
  definition. Its absolute-value formula, two-sided bounds, contraction,
  excess scaling and composition law are proved, including endpoint cases.
  The actual coordinatewise Euclidean map satisfies the corresponding norm
  bounds and preserves every centered closed ball. Its empirical excess
  scales exactly by a^2 and satisfies the stated terminal strict bound.
  These complete `lem:clipping` and `lem:vector`.

- The actual smooth three-statistic cutoff is constructed from the checked
  smooth transition, with range [0,1], all specified zero and one plateau
  conditions, and bounded first and second Frechet derivatives. Compact
  support bounds the transition derivatives; proved bounded-product and
  composition estimates give global bounds for the cutoff. The exact
  radius one half of min(1/2,c/2,d/6) works in the maximum coordinate norm,
  with positivity and the uniform plateau neighborhood proved explicitly.
  This completes `lem:core-cutoff-construction`.

- The actual core joint probability satisfies the full anisotropic
  variance inequality for every original weak H1 pair, with the specified
  axial and transverse constants. The proved interval spectral gap gives
  the conditional variance bound; the previously proved weak slicing
  theorem, based on smooth approximation and closedness, supplies every
  fiber premise. Exact total variance and the constructed conditional
  weak-gradient map combine this with the completed marginal estimate.
  Both coefficient limits and their common nonnegative eventual error
  tending to zero are proved. This completes `prop:core-variance-explicit`.
  The actual joint density and its normalization are identified explicitly.

- The actual core marginal density exp(-norm(y)^2)*Z_n(y) is identified
  with the proved Gaussian ball probability multiplied by the normalized
  partition ratio. The ratio has proved mass one, positive lower and finite
  upper bounds, C1 regularity and logarithmic gradient at most
  A*K1/sqrt(n). Applying the checked density perturbation theorem gives
  exactly d_n and m_n for every original weak H1 pair. The bounds
  d_n>=1/2, 1/2<=m_n<=3 and
  0<=m_n-1/2<=(3+L1)/sqrt(n) are proved on the stated dimension tail,
  together with m_n tending to 1/2. This completes
  `prop:core-marginal-direct`, using only the first-gradient bound.

- The normalized Gaussian law on every ball has the exact polar product
  law and a proved volume normalization. Differentiation of the radial
  average, vector integral Cauchy–Schwarz, the radial second moment, and
  the radial and spherical variance bounds yield n/(2*(n-1)) times the
  energy. The proof checks all moments, Fubini identities and the
  orthogonal energy decomposition. Weighted smooth graph approximation
  then proves the same estimate for every original weak H1 pair. The
  constant is uniform in the radius and is proved to converge to 1/2.
  This completes `prop:gaussian-ball-gap`. The reusable density transfer
  uses continuity of the actual L2 centering and gradient maps.

- The actual homogeneous extension from the unit sphere is globally
  Lipschitz, including at the origin, with bound M+2*L. Norm and normalization
  derivatives give its exact gradient f(u)*u plus the projected tangential
  gradient, and the two components have the stated squared-norm sum.
  Equality of the homogeneous functions for any two ambient extensions
  proves independence of the tangential gradient. This completes
  `lem:sphere-homogeneous`.
  Actual Gaussian polar laws give the homogeneous mean, the second moment
  d times the angular second moment, and energy equal to the angular second
  moment plus tangential energy. The Gaussian-null origin is handled
  explicitly. The checked Lipschitz Gaussian inequality and centering by
  the actual sphere mean give the exact spherical constant 1/(d-1).
  All angular measurability and L2 conditions are derived. The theorem
  includes the specified C1-neighborhood case and every smooth ambient
  restriction; the latter's sphere Lipschitz bound is also proved. This
  completes `prop:sphere-gap-explicit` without spherical spectral theory.

- The standard Gaussian variance inequality is proved with exact constant
  one, first for C1 Lipschitz functions and then for every scalar Lipschitz
  function. The actual covariance expectation has a proved derivative under
  a uniform integrable bound. Gaussian rotation followed by integration by
  parts in the velocity coordinate identifies that derivative without a
  Hessian. The gradient correlation is bounded by the energy using the two
  Gaussian marginal laws and the quadratic Young inequality. The fundamental
  theorem and the integral of sin give the sharp constant. A mean-value
  argument includes the required C2 functions with bounded derivatives.
  Actual smooth compact convolution preserves the Lipschitz constant, and
  its gradient is exactly the convolution of the original gradient.
  Lebesgue differentiation gives almost-everywhere convergence of those
  gradients; absolute continuity transfers it to the Gaussian measure.
  Dominated convergence proves convergence of energies and variances.
  These complete `lem:gaussian-poincare-smooth` and
  `lem:gaussian-poincare-lipschitz`. The stronger C1 proof avoids the
  second-derivative cancellation and bounds in the written proof; see
  `verification/formalization/GAUSSIAN_VARIANCE_PROOF.md` for the exact variant.

- Normalized polar integration now holds for nonnegative measurable and
  integrable signed functions, with the exact r^(d-1) density and d*v_d
  normalization of the actual volume.toSphere measure. Total measurable
  coordinates allow any fixed direction at zero. The actual stdGaussian
  has independent radius and uniform direction, radius second moment d,
  and zero mass at the origin; the laws also transfer to arbitrary Gaussian
  random variables. Uniform probability on the actual ball has radial
  density d*r^(d-1)/R^d on (0,R). All sphere, ball and radial normalization
  and probability claims are proved. This completes `lem:polar-probability`.

- Standard Gaussian integration by parts is proved for C1 functions with
  polynomial growth of the function and the directional derivative. The
  product-density identity, Euclidean change of variables and exact Gaussian
  density derivative discharge every integrability requirement of ambient
  integration by parts. The Gaussian is the actual pinned stdGaussian law.
  Its product rotation has the same law, the first rotated marginal is
  standard Gaussian, every polynomial in the sum of the two norms is
  integrable, and its squared-norm moment equals the dimension. These results
  also transfer to arbitrary independent random variables with the specified
  Gaussian laws. This completes `lem:gaussian-ibp-rotation`.
- Scalar Lipschitz functions have the actual classical gradient as their weak
  gradient on every open domain. Rademacher and differentiation under the
  integral with an integrable Lipschitz bound prove a global integration by
  parts identity; scalar Lipschitz extension transfers it to compact interior
  tests. The Euclidean gradient norm is bounded by the Lipschitz constant.
  All L2 hypotheses follow on bounded open subdomains. Smooth convolution
  has the exact vector gradient formula and uniform error at most L*delta.
  The actual rescaled kernel has mass one by the dilation Jacobian, smoothness
  and support in the radius-delta ball. The distance-defined interior is open,
  and equality of the integrands proves independence from extensions there.
  The resulting theorem applies to arbitrary open domains, including unbounded
  domains and functions that are not globally L2. This completes
  `lem:lipschitz-mollifier`. The global Lipschitz integration by parts identity
  is proved in this support library; the pinned Mathlib smooth identity alone
  does not apply to functions that are differentiable only almost everywhere.
- The truncated radial Gaussian law is constructed from its actual density
  r^(n-1)*exp(-r^2) on (0,R), with finite positive normalization and the
  exact weighted integral formula. The fundamental theorem proves its
  second moment is n/2-R^n*exp(-R^2)/(2*Z), hence at most n/2, including
  n=1. This completes `lem:gaussian-radial-moment` independently of the
  still unproved radial variance inequality.
  The interval curvature identity is also proved from the derivative of
  -w*p*q^2. Together with the energy identity and the actual C2 flux
  representative, it proves rho<=mu for every positive Neumann form
  eigenvalue of exp(-U) on (0,A), hence for the constructed first positive
  value. The spectral expansion now proves the bound on every mean-zero
  graph element. Exact probability normalization and centering give the
  variance inequality for every original weak pair. Translation transports
  arbitrary interval endpoints, the two within derivatives of the potential
  and all normalized integrals. This completes `lem:interval-curvature-gap`.
  The identity requires no third derivative of the eigenfunction.
  For the radial potential r^2-(n-1)*log(r), the two actual derivatives give
  curvature 2+(n-1)/r^2>=2 on each positive truncated interval. The constructed
  normalized radial law on (epsilon,R) therefore satisfies the variance
  bound with constant 1/2 for all its ordinary weak pairs. The actual
  restriction of the full radial probability is a bounded positive weight
  on every positive truncated interval, so full weighted L2 data and local
  absolute continuity give those ordinary weak pairs. Dominated convergence
  proves convergence of all unnormalized moments, including the first
  moment and normalization. Their positive normalized limits yield the
  full radial variance bound with the exact constant 1/2. The final theorem
  derives measurability and both L2 conditions from local absolute continuity
  and integrability of f^2+(deriv f)^2. This completes
  `lem:gaussian-radial-gap`, without any boundary value or regularity at zero.

- Bounded local C1 multipliers preserve every actual weak pair on a bounded
  nonempty open convex domain, with the exact product gradient. Local
  integration by parts, actual smooth graph approximation, both component
  L2 limits and closedness prove this without an ambient extension. The
  weighted result and the constant-one specialization are included.
  A positive normalized C1 density with logarithmic gradient bounded by
  delta now transfers an actual variance bound C to the constructed
  changed probability measure. The constant is exactly
  C*(1+s)/(1-C*delta^2/4*(2+s^(-1))), under positivity of the denominator.
  The proof constructs the square-root weak pair, proves the orthogonality
  estimate and product energy bound, and centers by the changed-measure
  mean. These complete `lem:c1-multiplier-explicit` and
  `prop:small-log-gradient-gap`.

- The joint and marginal densities now define actual bounded positive
  weights and probability measures. Exact conditional Fubini and equality
  of the unnormalized masses justify their separate normalizations.
  Conditional averaging is a constructed continuous linear map on scalar
  and vector L2, with operator norm at most one. Conditional covariance
  is a constructed scalar L2 map with norm at most A. Its squared value
  is bounded by the coordinate variance times the conditional variance,
  hence by A^2 times that variance. All products and integrated variances
  are proved integrable. The integrated conditional variance equals the
  joint squared L2 norm minus the conditional mean's squared L2 norm;
  this proves its continuity under L2 convergence. The new local classical
  gradient lemma proves the original weak identity from differentiability
  inside the open domain and L2 data, without a global extension assumption.
  The actual conditional Sobolev map is now constructed as a continuous
  linear map. Its scalar and gradient representatives are the original
  conditional integral and mean-transverse-gradient minus covariance
  correction. Ambient smooth approximation on the actual convex cylinder
  and closedness of the marginal weak graph establish the formula for
  every weak pair. The exact energy inequality has coefficients (1+s)
  and (1+s^(-1))*A^2*K1^2/n and retains the integrated conditional variance.
  This completes `prop:conditional-weak` on the actual convex domains of
  the route. No global parameter extension or nonconvex density result
  is assumed.

- The actual finite conditional kernel is constructed and differentiated.
  Its partition integral has the stated positive lower and finite upper
  bounds and equals the existing interval weight mass. The normalized kernel
  integrates to one and agrees with the existing probability density. Its
  actual conditional mean lies in [0,A], its variance lies in [0,A^2], and
  the parameter derivative of its mean is minus its variance. Every C1 test
  on a neighborhood of the closed integration cylinder has the conditional
  gradient equal to the mean of its parameter gradient minus its covariance
  with the axial coordinate times the parameter gradient. Compact parameter
  neighborhoods provide actual integrable differentiation bounds; all partial
  derivative regularity assumptions are discharged from the C1 test.
  Local Rademacher and countable local-a.e. gluing establish the actual
  marginal Hessian identity almost everywhere for locally C1,1 parameters.
  The negative rank-one variance term yields the exact lower coefficient
  `2 - (A*K2 + A^2*K1^2)/n`, whose limit is proved with constants fixed in
  advance. The conditional Sobolev construction above now extends this
  gradient formula to the actual weak graph.

- The general strict half-gap deduction for a symmetric weighted cylinder.
  An actual half variance inequality with a constant strictly above the
  constructed mixed ground value identifies that value with index one of
  the constructed full Neumann spectrum. Every full eigenfunction there is
  odd, the eigenspace has dimension one, and a witness is strictly positive
  a.e. on the positive half and negative a.e. on the negative half. The proof
  includes preservation of normalized means, zero mean at a positive
  eigenvalue, and separate even and odd Rayleigh lower bounds. This is
  recorded as partial progress on `cor:core-parity-gap-explicit`: the actual
  core variance and comparison hypotheses still have to be proved.

- The actual half/full eigenfunction correspondence for both cylinder
  parities, in both directions and with both normalized and unnormalized
  weights. Every full test splits into a half extension of matching parity
  and a component with zero scalar and energy pairing. The mixed half test
  has the actual zero trace. The common pairing factor preserves the
  eigenvalue and the nonzero condition. Conversely, restricting any full
  eigenfunction of the given parity yields the corresponding half-form
  eigenfunction, against every admissible half test.

- Orthogonal changes of variables preserve actual weak pairs and Sobolev
  graphs, with the exact transformed gradient, norm and energy. Axial
  reflection exchanges cylinder halves and transports their endpoint traces.
  The actual weighted reflection is an involution whenever the bounded
  density is symmetric a.e. Its even and odd continuous linear projections
  are idempotent and decompose every graph element, with separate scalar L2
  and energy orthogonality and exact squared-norm and energy splittings.
  The full unweighted half correspondence is also constructed: compatible
  half pairs glue isometrically, and restriction is its inverse. Even
  extension maps the entire half graph onto the even full graph; odd
  extension maps the original zero-trace half kernel onto the odd full
  graph. Both are actual continuous linear equivalences, with restriction
  as inverse and exact factor-two unweighted scalar and energy pairings.
  The weighted half correspondence is now constructed as well. The odd
  half source is the existing mixed form space, and restriction inverts
  both weighted extensions. Reflection proves that the two half measures
  have equal mass. Scalar pairings, energies and graph squared norms
  double for unnormalized weights. The actual separate probability
  normalizations cancel this factor, giving linear isometric equivalences
  onto the weighted even and odd spaces, with exact bilinear energies.

- Two actual weak pairs on adjacent cylinder slabs glue precisely when their
  interface traces agree. Translation constructs the slab traces, and smooth
  graph density proves necessity. Integrated fiber Green identities cancel
  the common-face term; smooth axial cutoffs and dominated convergence give
  all transverse identities. The criterion allows arbitrary values of both
  piecewise components on the null interface, arbitrary interval endpoints,
  and bounded positive weights.

- An attained lowest form value on a closed weighted Sobolev subspace is
  nonnegative, has a strictly positive a.e. eigenfunction, and is simple.
  Compactly supported weak tests and stability under the negative part
  suffice. Testing the negative part proves that every lowest eigenfunction
  has a strict sign; a nonzero orthogonal remainder would contradict the
  nonvanishing of its integral pairing. Every supported weak cylinder pair
  has zero endpoint trace, so the actual mixed form satisfies the test
  condition. The constructed mixed and full Neumann ground states are
  strictly positive a.e. and their eigenspaces have dimension exactly one.
  The Neumann assertion concerns its zero mode.

- A nonnegative nonzero local weak eigenfunction is strictly positive almost
  everywhere. A separated-set variance estimate and the explicit choice
  `epsilon=delta*exp(-L)` exclude simultaneous positive masses of zero and
  positive values in an interior ball. Actual bump cutoffs and Poincare supply
  the uniform variance bound. Connectedness propagates the local alternatives,
  and an explicit countable subcover controls the exceptional null sets.

- Explicit globally C1 reciprocal and logarithm extensions have bounded
  derivatives and the required values on nonnegative inputs. Their weak chain
  rules and the actual smooth multiplier construct the localized reciprocal
  test. Testing the stated local weak eigenidentity proves the weighted
  logarithmic energy estimate with factor four. Restriction to any region
  where the cutoff is one gives the uniform unweighted bound `4*M/m`, with
  actual logarithmic H1 membership and no dependence on epsilon in the bound.

- Every actual Neumann or mixed cylinder eigenfunction satisfies the explicit
  essential bound `(exp(1)*C_N*(nu+1))^(d/4)` times its L2 norm. The proof
  optimizes the heat time and uses the full eigenspace identity, with no
  simplicity assumption. An already supplied continuous closure representative
  attains a maximum absolute value equal to this essential norm.
- Smooth bounded multipliers preserve the original weak graph, with the exact
  product gradient and compact support statement. Actual weighted graph
  products are constructed. Their cylinder endpoint traces equal the boundary
  multiplier times the original trace; an interior supported multiplier gives
  zero traces without requiring a continuous representative of the weak input.

- Explicit positive-time L1-to-L2 heat smoothing for the constructed Neumann
  and mixed cylinder operators, with the exact constant `(d*C_N/4)^(d/4)`.
  The proof uses the actual form lift, energy derivative, L1 contraction and
  scalar decay. Self-adjointness and admissible positive-part L2 tests then
  prove the essential L2-to-L-infinity bound with the same constant. Actual
  L-infinity membership is proved for every L2 input; continuity is a separate
  obligation.

- The actual weighted finite averages have an exact squared-norm decomposition.
  Weighted cell Poincare gives the sharp density ratio, and the positive cell
  mass gives the L1-to-L2 average bound. The constructed Voronoi averages
  therefore satisfy both estimates with the written constants. Optimizing
  the scale proves the explicit inhomogeneous Nash inequality on every actual
  graph element, with its positive constant and both small- and large-scale
  cases. It applies directly to the mixed subspaces as well.

- Explicit uniform local volume bounds at every point of a convex domain’s
  closure, including the normalized weighted lower bound. Finite separated
  centers construct actual strict Voronoi cells: open, convex, disjoint,
  nonempty, with diameter at most twice the mesh size and the stated uniform
  positive mass. Proper affine tie sets are null, giving coverage almost
  everywhere for both volume and normalized weight.

- Compact-test L² integrability, linearity and a.e. invariance of weak pairs,
  and weak-gradient uniqueness on arbitrary open sets.
- Continuous compact-test functionals on the existing L² Hilbert product;
  the weak graph as their closed-kernel intersection; completeness; coordinate
  contractions; injectivity of the scalar coordinate on open sets; and maps
  in both directions between graph elements and original weak pairs.
- The classical/weak gradient identity for C¹ functions with L² data, smooth
  compact-test admissibility, and constant-test admissibility at finite volume.
- The actual unweighted variational resolvent, constructed from the adjoint
  of the scalar inclusion: its unique variational solution, contraction,
  positivity as a quadratic form, self-adjointness, and injectivity. Compact
  tests separate L² functions, which also proves that the inclusion has dense
  range. Form eigenfunctions satisfy the corresponding resolvent equation.
- Exact equivalences for all three original eigenfunction predicates:
  eigenfunctions, first positive eigenfunctions, and a.e. simple first
  eigenfunctions. These retain all original H¹ tests and ambient representatives.
- Nonnegativity of weak eigenvalues, zero mean at a nonzero eigenvalue on
  finite-volume sets, and orthogonality at distinct eigenvalues, including
  bounded positive weights. A nonzero-eigenvalue representative takes both
  positive and negative values in the domain; this does not require continuity.
- Zero weak gradient implies an a.e. constant on every preconnected open set.
  For the weighted graph at finite volume, zero energy is equivalent to a
  constant scalar representative. The weighted zero eigenspace is characterized
  exactly, with the eigenfunction predicate excluding the zero function.
- Local scalar mollifications are smooth, and their directional derivatives
  equal the mollified weak gradients when their translated supports lie inside
  the domain. A normalized shrinking bump family converges a.e. The local
  constancy theorem uses these results. General shrinking probability kernels
  converge in L² for real Hilbert-valued functions, with a uniform supremum
  estimate over small translations. On buffered subdomains, the smooth compact
  mollifications approximate both weak components and converge in the actual
  Sobolev graph norm.
- The sharper component bound for test functionals, linearity in the direction,
  and equivalence of all-direction tests with tests in any basis.
- Bounded positive changes of measure, identical null sets and Lp membership,
  canonical continuous L² equivalences with squared-norm bounds, and probability
  normalization. The actual weighted graph has its weighted Hilbert norm,
  unchanged distributional identity, closedness, completeness, coordinate
  contractions, injectivity, and continuous symmetric nonnegative energy.
- Scaling and normalization invariance of weighted weak eigenvalues, and the
  exact equivalence between weighted raw eigenfunctions and graph form
  eigenfunctions.
- The variational resolvent on general complete form spaces, with both
  directions of the eigenfunction correspondence. For a closed subspace
  containing all compact test pairs, scalar density is proved without assuming
  H¹ density. The general subspace resolvent construction applies to these
  proved weighted data. The interval and cylinder mixed trace spaces are constructed below; other mixed domains remain.
- The convex inner-buffer lemma: the homothety preimage is bounded, open and
  convex and contains the closure plus a uniform closed ball of the exact
  radius `(1-t)r/(2t)`.
- Exact affine change of variables, L² norm bounds, a.e. representative
  compatibility, and strong L² continuity for contractions. The weak affine
  pullback has the exact scaled gradient and converges in both components.
- Smooth compact ambient functions approximate every weak pair on a nonempty
  bounded open convex domain, in the actual graph norm and in both component
  L² norms. The same approximation converges in every bounded positive weighted
  graph. The smooth supports need not be contained in the domain.
- The cell Poincaré estimate for every original weak pair on a bounded open
  convex cell, with explicit constant `2^d / 2 * L^2`. The proof includes
  line-segment calculus, both nonsingular changes of variables, Fubini, the
  exact variance identity, and passage from smooth functions through the
  continuous L² centering operator.
- Actual finite cell-average operators on L²: their representatives, finite
  indicator spans, contraction bound, and exact error formula. Euclidean grid
  cells are open, convex and disjoint; the discarded faces are null and only
  finitely many cells meet a bounded domain. The mesh error has the stated
  constant, and operator-norm convergence proves compact scalar inclusion
  for both unweighted and weighted graphs. Their Neumann resolvents are
  consequently compact on bounded open convex domains.
- A complete ordered spectral basis constructed from Mathlib's compact
  self-adjoint theorem, with finite multiplicities and eigenvalues tending to
  infinity after the resolvent transformation. The actual form lifts and
  their normalized Hilbert basis prove the norm and energy series, the
  unique-lift converse, and the full min–max formula. Every weak eigenvalue
  occurs in the list. The concrete domain L² spaces are proved infinite
  dimensional; the constant zero mode is simple and the next Neumann
  eigenvalue is positive and attained. The unweighted realization uses the
  original `IsFirstNeumannEigenfunction` predicate.
- The generic compact spectrum construction for complete form subspaces,
  with concrete compactness and zero-exclusion lemmas for weighted graphs.
  The actual interval and cylinder mixed subspaces and compact-test containment
  are supplied below; other mixed geometries remain.
- The actual spectral heat operators, defined by bounded Hilbert-basis
  multipliers: their convergent series, contraction, self-adjointness,
  semigroup law, strong continuity, and action on every form eigenvector.
  For positive time the form-domain characterization supplies a unique lift,
  whose energy is bounded by the sharp constant `1/(2*exp(1)*t)` times the
  initial scalar squared norm.
- The volume-preserving real coordinate of the original Euclidean line,
  with both directions of the weak-derivative bridge. Actual interval weak
  pairs have unique continuous, absolutely continuous representatives, with
  the original derivative a.e.; integration by parts proves the converse.
  The sharp square-root modulus and supremum estimates use the actual L²
  norms. Point evaluation, including both endpoint traces, is constructed
  as a bounded linear map on the existing Sobolev graph.
- The weighted zero-left-trace space is the kernel of a constructed trace
  map. It is closed and complete, contains every compact test, excludes
  nonzero constants, and has dense compact scalar inclusion. Positive
  continuous interval weights produce actual bounded densities, with an
  exact integral formula in real coordinates. Compactness is instantiated
  from the already proved general convex inclusion theorem.

- Actual weighted interval weak eigenfunctions have C² representatives and
  C¹ weighted flux, satisfying the classical equation and the Neumann or
  mixed endpoint conditions. Conversely, the classical problems imply the
  exact weak identities for every admissible H¹ test. Compact-interval linear
  ODE uniqueness proves proportionality; a.e. representatives and scalar
  injectivity transfer it to the actual graph eigenspaces, whose dimensions
  are at most one.

- Actual full and mixed interval compact spectra, with the mixed min–max,
  exact energy series, form-domain characterization, and constructed L² heat
  operators. Every spectral eigenspace for a positive C¹ weight has dimension
  exactly one. The mixed ground eigenvalue is positive; the Neumann zero mode
  and next positive eigenvalue are identified.
- Taking the absolute value of a classical interval representative produces
  an actual zero-trace graph element with unchanged norm and energy. The
  Rayleigh minimum implies the full weak eigenfunction identity by a proved
  quadratic-form argument. ODE uniqueness from any initial point and the
  integrated flux equation then prove strict ground-state positivity and
  strict derivative positivity. The normalized mixed ground representative
  is constructed with value one at the right endpoint and retains the C²,
  boundary, differential-equation and all-H¹ weak-test conclusions.

- Relative positive weight bounds give the exact m/M and M/m comparisons
  for every ordered Neumann and mixed eigenvalue. The proof maps min–max
  subspaces through the canonical equivalence of actual weighted graphs and
  proves invariance of the mixed trace kernel. The full Neumann space is
  compared, so no weighted mean-zero space is held fixed. Positive rescaling
  and probability normalization preserve every ordered eigenvalue.

- The unique baseline root of 4k + arctan(k) = pi is constructed by the
  intermediate value theorem and strict monotonicity. Explicit differentiation
  proves the normalized mixed solution, its precise eigenvalue bounds, both
  boundary values, right Neumann condition and strict positivity.
- The explicit baseline equals the actual mixed ground eigenvalue; the
  normalized representatives agree on the whole closed interval. Positivity
  and the full weak test identities prove the eigenvalue identification. The
  actual Rayleigh bound proves leastness among all nonzero classical mixed
  solutions, and Cauchy uniqueness gives their one-dimensional ground span.
- Every positive classical Neumann eigenvalue for drift a on [0,A] is
  exactly a²/4 + (j*pi/A)², j >= 1, and every listed value has a constructed
  smooth solution. Explicit hyperbolic, affine and oscillatory solutions plus
  Cauchy uniqueness prove necessity. Both directions use the same closed
  interval derivative convention. The zero eigenspace consists of constants.

- Uniform interval perturbation: the actual ordered eigenvalues obey
  the exact exponential comparisons and converge to their baseline values.
  Positive constants give a uniform mixed ground bound and spectral gap. The
  actual Neumann gap is at least exp(-epsilon*A²)*(1+pi²/A²) for every a >= 2.
  The normalized mixed ground and its first derivative converge uniformly to
  the explicit baseline on [0,4]. This follows directly from a proved
  time-reversed Gronwall estimate and explicit coefficient bounds.
- Positive-time mixed heat has a continuous representative on the closed
  interval. The actual form lift, graph norm estimate and positive normalized
  density lower bound give uniform L2 smoothing. Spectral orthogonality gives
  decay on the ground complement; the normalized positive ground gives the
  exact integral projection formula. Both uniform estimates hold in the
  supremum norm of continuous functions on [0,A], for arbitrary L-infinity
  input data under the actual probability weights. This completes the uniform
  interval proposition and its variational spectral discharge.

- The bounded C1 chain rule is proved for the original weak pairs on every
  bounded nonempty open convex domain, and for equivalent weighted graphs.
  Both raw L2 components pass through the closed graph. The scalar composition
  uses the derivative Lipschitz bound; a dominated coefficient-product estimate
  controls the gradient limit along a proved a.e. convergent subsequence.
- A weak gradient vanishes almost everywhere on every level set of its scalar
  function. Smooth arctangent regularizations tend uniformly to zero while
  their derivatives tend to the level indicator. Dominated L2 convergence and
  uniqueness of the weak gradient prove the assertion without assuming a
  pointwise differentiable representative.
- Absolute values, positive and negative parts and shifted positive parts have
  the exact sign/indicator weak gradients. Their actual graph operations are
  constructed, and absolute/positive/negative parts are continuous in graph
  norm, including equivalent weighted graphs. The discontinuity of the sign
  at zero is handled by the proved vanishing of the limiting gradient there.
  This completes the truncation proof unit.
- For every positive step, Lax–Milgram constructs the actual variational
  resolvent, with uniqueness, L2 contraction, self-adjointness and its exact
  eigenvalue action. Negative-part testing proves positivity for the full
  weighted Neumann resolvent. Linearity gives order preservation; constants
  are fixed, so every constant interval is preserved and the essential
  supremum contracts. The actual mixed-cylinder version is now constructed as well: negative-part
  testing proves positivity, and shifted positive-part testing proves upper
  barriers without using a nonzero constant as a mixed form test. Negation
  gives lower barriers and essential-supremum contraction.
- Backward Euler iterations of the actual positive-step resolvent converge
  strongly to the spectral heat operator. The scalar exponential limit and
  Parseval's identity give a summable coefficient bound. Almost-everywhere
  closed constraints pass to Lp limits through a convergent subsequence.
  Thus the actual weighted convex Neumann heat flow preserves nonnegativity,
  order and [0,1], contracts the essential supremum, fixes constants, and
  preserves the weighted integral of every L2 input. The same Euler limit is
  instantiated for the actual mixed cylinder spectrum. It proves positivity,
  order, preservation of [0,1], essential-supremum contraction and bounds
  between zero and one for the heat evolution of the L2 constant input.
- The original Euclidean cylinder has a constructed linear coordinate
  equivalence with the axial/transverse product and exact product volume,
  including restricted measures. Its boundedness, openness and convexity
  are proved. Fubini gives L2 sections and a common subsequence on which both
  component section errors tend to zero. Smooth convex approximation and
  the closed real weak-derivative graph prove genuine weak pairs on almost
  every axial fiber. Actual interval graph elements and their unique AC
  representatives have the original axial derivative a.e. Their integrated
  squared graph norm equals the scalar plus axial-gradient squared integrals
  and is bounded by the full cylinder graph norm. This completes the cylinder
  slices unit.
- Both actual cylinder endpoint traces are constructed as bounded linear maps
  to transverse L², with the exact 2/A and 2A component estimate. Explicit
  endpoint integral formulas prove measurability. The maps agree with every
  continuous closed-cylinder representative and commute with positive,
  negative and shifted positive parts. Fiber integration by parts holds for
  every absolutely continuous scalar test. The equivalent weighted graph has
  the same traces, with an explicit bound from the density lower bound.
  Compact interior tests have zero trace.
- The actual mixed cylinder form space is the zero-left-trace kernel. It is
  closed and complete, contains the compact tests, excludes nonzero constants,
  and has injective dense compact scalar inclusion. Its constructed ordered
  spectrum has a positive attained first value, the full min–max formula,
  energy series and form-domain characterization. Actual absolute, positive,
  negative and nonnegatively shifted positive parts preserve this space.
- Absolute value preserves the scalar norm and weighted gradient energy.
  Applied to an actual lowest eigenvector and the global Rayleigh bound, it
  gives a nonzero nonnegative ground eigenfunction for both the full Neumann
  and mixed cylinder forms. The subsequent strict positivity and simplicity
  results now apply to both of these constructed ground states.

- The actual Neumann and mixed cylinder heat operators contract the L1 norm
  of every L2 input. Positivity gives absolute-value domination, and symmetry
  with the proved bound on the image of one gives the integral estimate.
- The exact positive-time derivative of exp(-2 eta t) times the heat squared
  norm is proved for every eta >= 0. A summable uniform derivative bound
  justifies differentiation of the eigenbasis series. Parseval and the actual
  form-lift energy identify both sums; differentiability is on (0,infinity).
- The scalar Nash differential inequality yields the exact power decay bound
  without assuming any value at time zero. Antitonicity, the inverse-power
  derivative, the mean-value theorem and a one-sided limit supply the proof.

The 14 earlier statement-audit lemmas were migrated without changing their
names into `HotSpots/Foundations/Basic.lean`. The support library never imports
`Showcase`; there is no cycle through the unfinished main theorem.

Eighty of the 204 selected route units remain unimplemented. The general
`resolvent_compact_of_inclusion` premise is now discharged for bounded open
convex domains, and the ordered spectrum and spectral heat semigroup are
constructed. Neumann and mixed-cylinder heat positivity are now proved
almost everywhere. Finite-order boundary elliptic regularity is proved. Continuous boundary
heat representatives still require further arguments.

## Remote verification

The current support axiom audit passed for all **10661** public and private
support declarations, including definitions and generated declarations. The
combined build passed with only the expected warning for the unchanged main
placeholder. The earlier foundation checkpoint is preserved in commit `6eb628a`;
its audit covered 169 support declarations.

All Lean compilation runs via `ssh lukas@lemma.farm`, in `/home/lukas/HotSpots`,
using `/home/lukas/.elan/bin/lake`, Lean 4.33.0, and Mathlib
`db584cd6d46c92f209a44c0f1c829460d327499d`. Dependencies are never updated by the
sync script. The remote project uses its existing shared package cache.

From this local checkout:

```sh
python3 verification/formalization/check_foundations.py
```

This checks the original definitions and target against the preserved
handoff, syncs implementation sources, builds `HotSpots` and `Showcase`, then
runs the support axiom audit and the current statement audit remotely.
`CheckFoundations.lean` examines every public and private HotSpots support
declaration and rejects any axiom except `propext`, `Classical.choice`, and
`Quot.sound`. It rejects `sorryAx` and kernel-external computation axioms.
The separate main audit still reports its unfinished dependency.

Saved outputs and source hashes are in `verification/formalization/`.
`checked-state.json` describes the last successful complete verification run;
compare its hashes after further edits. Historical audit logs and package
manifests describe the original delivery and have not been rewritten.

For one implementation target or one audit file:

```sh
python3 verification/remote_check.py build HotSpots.Foundations.NeumannResolvent
python3 verification/remote_check.py lean verification/formalization/CheckFoundations.lean
```

## Next dependency checkpoints

1. Construct the actual finite-smooth boundary realization of spectral heat.
2. Discharge the existing smooth heat premise and sharp gradient estimate,
   then continue the selected route.

Compile and audit each completed dependency slice. A desired spectral or heat
record must not replace construction of its witness. Keep new mathematical
gaps and conditional results explicit; preserve the original final target.
