# Ongoing unit 123: finite extension and elementary embedding

This unit is complete. Verified coverage is 123/204 (60.3%). All 76 modules
are imported through `FiniteExtensionEmbedding` and `HotSpots.lean`. The full
remote audit at 2026-09-08T21:02:06.579388+00:00 checked 9,568 support
declarations; the root build completed 9,714 jobs.
Compile only via `verification/remote_check.py`, one process at a time.

## Selected obligation

`lem:finite-box-extension-embedding`, detailed_proofs.tex line 8847:

1. Actual density by positive normal translation and interior mollification
   simultaneously through every finite weak derivative order.
2. Vandermonde reflection coefficients, matching jets through order m-1,
   distributional gluing through m, L2 change-of-variable bound, bounded
   extension by density/completeness, and compact cutoff/zero extension.
3. Repeated coordinate FTC gives the compact smooth bound by the L1 norm
   of the full mixed derivative. Cauchy-Schwarz gives the H^(d+k) bound;
   uniform derivative limits and FTC produce the actual C^k representative.
4. Finite smooth partitions in actual graph charts/interior boxes produce
   bounded finite-order C^k extensions and unique closure representatives.

Do not replace these with assumed traces or an imported domain embedding.

## Target-checked construction

- `WeakPartialMollification`, `FiniteMollification`: actual weak derivatives
  of interior mollifiers; translated test supports stay inside the domain.
- `WeakArrayRestriction`, `WeakArrayRestrictionOperator`: componentwise
  restriction, exact contraction, bounded linear operator.
- `WeakArrayConvergence`, `BufferedKernels`, `FiniteMollificationLimit`,
  `FiniteBufferedDensity`, `FiniteSmoothPairs`: all finite components converge
  for the concrete buffered smooth kernels. Smooth-pair closure is genuine.
- `WeakPartialTranslation`, `WeakArrayTranslation`, `L2DomainShift`,
  `WeakArrayTranslationLimit`: actual translated weak arrays and L2 continuity
  on a fixed smaller set. No weak derivative of a scalar zero extension.
- `HalfBoxNormalBuffer`, `HalfBoxFiniteDensity`, `FullBoxFiniteDensity`:
  actual density on literal half boxes and interior boxes. Positive normal
  shift is `(R-r)/4 * (1/2)^j`, with strictly smaller mollifier radius.
- `FiniteTranslatedDensity`, `AxialBoxDensity`: the same construction in
  first-coordinate slab notation, used by existing proved slab gluing APIs.
- `FiniteReflectionCoefficients`: nodes `-(j+1)`, inverse Vandermonde matrix,
  exact moment equations and matching-jet identity.
- `SmoothSlabGluing`, `SmoothWeakArray`, `FiniteSmoothGluing`: actual smooth
  derivatives form the finite arrays; matching values derive H1 trace equality
  and remove each interface distribution successively through order m.
- `AxialScaling`, `SmoothTestOperations`, `FiniteReflectionJets`: actual
  coordinate scaling and smooth weighted sums. `leftJet` is the explicit sum
  `c_j * node_j^(normalCount word) * D_word(phi)(scale_j x)`. Its ordinary
  derivative is the next jet, and all required jets match at the flat face.
- `BoundedL2Pullback`, `AxialScalingMeasure`: exact pushforward volume factor
  `ofReal(abs(t^-1))`, proved using real scaling, product measure and the
  coordinate isomorphism. Measure domination gives the actual bounded L2 map.
- `SlabL2JoinOperator`, `FiniteLpSum`, `FiniteReflectionAmbient`: bounded
  linear reflection on arbitrary finite L2 arrays, agreeing exactly with
  the actual weak smooth extension.
- `FiniteReflectionLimit`, `AxialFiniteExtension`: closedness passes the
  explicit bounded operation to limits of smooth arrays. The negative edge
  is `-r/(m+1)`, all sampled points lie in the positive box. `axialExtension`
  is an actual bounded linear map from the larger positive box, preserving
  every derivative component on the smaller positive box.
- `WeakPartialOrthogonal`, `WeakArrayPermutation`, `WeakArrayDomainEquiv`:
  actual single-direction orthogonal transport and finite coordinate-word
  reindexing, with bounded linear array maps and scalar identities.
- `HalfBoxAxisSwap`: exact swapping of first and last axes, with literal
  half-box and extended-box set identities. Target compilation succeeded
  once swap theorem names were corrected.
- `WeakPartialSupport`, `FiniteWeakSupports`: weak uniqueness proves that
  every finite derivative vanishes outside the scalar's closed support.

## Further target-checked construction

- `HalfBoxFiniteExtension`: composes the two coordinate swaps with the
  bounded axial extension. Proves scalar preservation on the smaller literal
  half box and a bounded operator norm.
- `WeakPartialSupportedExtension`: inserts a genuine compact cutoff into
  every test to justify zero extension of a compactly supported derivative.
- `FiniteZeroExtension`: combines finite weak support locality, the actual
  cutoff array map, and componentwise L2 zero extension into a bounded linear
  global finite-array operator. It records both the inside scalar identity
  and the fixed compact support.

- `CompactFiniteExtensionData`, `BoxClosureCutoff`,
  `BoxCompactFiniteExtension`: fixed-support bounded linear global extensions
  for literal half boxes and interior boxes, with the actual a.e. identity.
- `CoordinateFTC`, `RepeatedCoordinateFTC`: repeated coordinate scalar FTC
  and Tonelli give the bound by the L1 norm of the full mixed derivative.
- `SmoothDerivativeSupport`, `MixedDerivativeBound`,
  `SmoothArrayPointwiseBound`: support locality, compact-support
  Cauchy-Schwarz, and the H^(d+k) bound for every derivative word through k.
- `SmoothTestAlgebra`, `CompactExtensionIdentities`,
  `CompactGlobalFiniteDensity`: compact global arrays have genuine smooth
  approximants in the entire finite-array norm, with one common compact support.
- `FiniteDerivativeUniformCauchy`, `L2PointwiseIdentification`,
  `CompactArrayContinuousLimit`: uniform Cauchy estimates and actual L2
  identification of the continuous compact limit.
- `FiniteDerivativeOperator`, `CoordinateDifferentialLimit`,
  `FiniteUniformJetLimit`, `CompactArrayCkLimit`: the coordinate uniform
  derivative limits assemble into an actual Frechet derivative; induction
  produces actual ContDiff k and all finite coordinate derivative bounds.
  The proof uses elementary convergence of derivatives, not Sobolev embedding.
- `FiniteCkExtensionData`, `BoxCkExtension`: actual linear value maps to C^k
  functions with global derivative bounds, compact support and a.e. agreement.
  Continuity plus a.e. uniqueness establishes linearity of the chosen limits.
- `FiniteTruncationOperator`, `FiniteCkHigherOrder`: bounded finite-array
  truncation supplies the result for every m >= d+k, including literal boxes.
  `CkExtensionData D S k m` has a default final parameter m := d+k.
- `FiniteSmoothPartition`: an actual finite smooth partition subordinate
  to a supplied finite bounded open cover of a compact set. The members
  are compact smooth tests; their sum is one on that compact set.
- `FiniteVolumePullback`, `FiniteVolumePullbackOperator`: the actual weak
  chain rule, finite coefficient product rule and induction establish all
  finite orders for arbitrary smooth volume preserving homeomorphisms on
  bounded open domains. A sequential closed graph proof supplies the CLM.
- `SmoothVolumeChart`: geometric smoothness and volume identities in both
  directions; actual array maps follow from the preceding theorem.
  Constructors currently include identity, composition, inverse and graph shear.
- `ChartCompactExtension`, `ChartLocalExtension`: actual compact extensions
  are transferred back to physical coordinates, preserving scalar data on the
  smaller chart. `local_chart` accepts just the original local box array.
- `CompactOperatorCk`: a fixed-support bounded linear map from any normed
  space into global H^(d+k) arrays has an actual bounded linear C^k realization.
  This supports a finite family of local arrays without a global H^m premise.

The final assembly and geometric construction are fully audited:

- `FiniteChartAssembly` proves a.e. agreement, fixed support, and Ck realization.
- `FiniteBoxChartCover` constructs local operators from actual box geometry.
- `FiniteDomainCkExtension` supplies local-family/global-input extensions and
  closure uniqueness.
- `RigidVolumeChart` supplies translations, orthogonal maps, their graph
  compositions, and localization of a locally smooth graph.
- `BoxChartGeometry.of_local_equations` constructs the cover from actual
  graph equations in full neighborhoods; extensions are not assumed.
- `FiniteExtensionEmbedding` is the root and final statement wrapper.

The semantic receipt and file list are in `route-progress.json`. Continue with
`lem:neumann-boundary-h2` and `prop:neumann-elliptic-finite-regularity`.
The next authorized GitHub publication threshold is 124/204.
