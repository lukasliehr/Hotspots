import HotSpots.Core.SpectralGap.CylinderMixedFiberGreen
import HotSpots.Barrel.RadialSpectrum.CylinderProductTest
import HotSpots.Core.ProductMixing.CylinderTransverseSections
import HotSpots.Core.ProductMixing.ProductCylinderEigenfunction
import HotSpots.Spectrum.Forms.WeightedEigenfunctionBridge

/-! The one-factor weak identities used to prove the product cylinder
eigenidentity against arbitrary mixed graph tests. -/

noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 4000000
open MeasureTheory Set Filter
open scoped Topology ContDiff NNReal

namespace HotSpots.ProductCylinderWeight

open WeightedSobolev RealLine

theorem scaled_interval_integral {A : ℝ} (hA : 0 < A) {w : ℝ → ℝ}
    (hw : ContinuousOn w (Icc 0 A)) (hp : ∀ t ∈ Icc 0 A, 0 < w t)
    (s : ℝ≥0) (hs : 0 < s) (F : Space 1 → ℝ) :
    (∫ x, F x ∂((Interval.continuousWeight hA w hw hp).scale s hs).measure) =
      (s : ℝ) * ∫ t in Ioo 0 A, w t * F (RealLine.point t) := by
  rw [BoundedWeight.integral_scale, smul_eq_mul,
    Interval.continuousWeight_integral_ambient]

@[simp] theorem axial_axialGradient {n : ℕ} (g : ℝ → ℝ) (z : Space (n + 1)) :
    Cylinder.axial n (Cylinder.axialGradient n g z) = g (Cylinder.axial n z) := by
  change g (z 0) * 1 = g (z 0)
  ring

@[simp] theorem transverse_axialGradient {n : ℕ} (g : ℝ → ℝ) (z : Space (n + 1)) :
    Cylinder.transverse n (Cylinder.axialGradient n g z) = 0 := by
  simp [Cylinder.axialGradient, Cylinder.axis, Cylinder.transverse]

@[simp] theorem point_axial {n : ℕ} (x : Space 1) (y : Space n) :
    Cylinder.axial n (point n (x, y)) = RealLine.coordinate x := by
  change (Cylinder.coordinate n (Cylinder.point n (RealLine.coordinate x, y))).1 = _
  rw [Cylinder.coordinate_point]

@[simp] theorem point_transverse {n : ℕ} (x : Space 1) (y : Space n) :
    Cylinder.transverse n (point n (x, y)) = y := by
  change (Cylinder.coordinate n (Cylinder.point n (RealLine.coordinate x, y))).2 = _
  rw [Cylinder.coordinate_point]

@[simp] theorem cylinder_point_axial {n : ℕ} (x : ℝ) (y : Space n) :
    Cylinder.axial n (Cylinder.point n (x, y)) = x := by
  change (Cylinder.coordinate n (Cylinder.point n (x, y))).1 = x
  rw [Cylinder.coordinate_point]

@[simp] theorem cylinder_point_transverse {n : ℕ} (x : ℝ) (y : Space n) :
    Cylinder.transverse n (Cylinder.point n (x, y)) = y := by
  change (Cylinder.coordinate n (Cylinder.point n (x, y))).2 = y
  rw [Cylinder.coordinate_point]

theorem classicalFlux_mixed_section {A α : ℝ} {w f g F H : ℝ → ℝ}
    (hA : 0 < A) (c : ClassicalFlux A α w f g) (hEnd : c.flux A = 0)
    (hgreen : ∀ ψ : ℝ → ℝ, AbsolutelyContinuousOnInterval ψ 0 A → ψ A = 0 →
      (∫ x in Ioo 0 A, H x * ψ x) = -(∫ x in Ioo 0 A, F x * deriv ψ x)) :
    (∫ x in Ioo 0 A, w x * g x * H x) =
      α * ∫ x in Ioo 0 A, w x * f x * F x := by
  have h := hgreen c.flux
    (by
      apply ContDiffOn.absolutelyContinuousOnInterval
      simpa only [uIcc_of_le hA.le] using c.flux_contDiff)
    hEnd
  have hleft : (∫ x in Ioo 0 A, H x * c.flux x) =
      ∫ x in Ioo 0 A, w x * g x * H x := by
    apply integral_congr_ae
    filter_upwards [c.flux_ae] with x hx
    rw [hx]
    ring
  have hright : -(∫ x in Ioo 0 A, F x * deriv c.flux x) =
      α * ∫ x in Ioo 0 A, w x * f x * F x := by
    rw [← integral_const_mul, ← integral_neg]
    apply integral_congr_ae
    filter_upwards [within_derivative_ae c.flux_derivative, c.value_ae] with x hx hvalue
    rw [hx, hvalue]
    ring
  rw [hleft, hright] at h
  exact h

theorem scaled_classicalFlux_mixed_section {A α : ℝ} {w f g F H : ℝ → ℝ}
    (hA : 0 < A) (hw : ContinuousOn w (Icc 0 A))
    (hp : ∀ t ∈ Icc 0 A, 0 < w t) (s : ℝ≥0) (hs : 0 < s)
    (c : ClassicalFlux A α w f g) (hEnd : c.flux A = 0) (a : ℝ)
    (hgreen : ∀ ψ : ℝ → ℝ, AbsolutelyContinuousOnInterval ψ 0 A → ψ A = 0 →
      (∫ x in Ioo 0 A, H x * ψ x) = -(∫ x in Ioo 0 A, F x * deriv ψ x)) :
    (∫ x, a * classicalSlope c (RealLine.coordinate x) * H (RealLine.coordinate x)
        ∂((Interval.continuousWeight hA w hw hp).scale s hs).measure) =
      α * ∫ x, c.value (RealLine.coordinate x) * a * F (RealLine.coordinate x)
        ∂((Interval.continuousWeight hA w hw hp).scale s hs).measure := by
  have heig := classicalFlux_mixed_section hA c hEnd hgreen
  have hleft : (∫ t in Ioo 0 A, w t * (a * classicalSlope c t * H t)) =
      a * ∫ t in Ioo 0 A, w t * g t * H t := by
    rw [← integral_const_mul]
    apply integral_congr_ae
    filter_upwards [c.flux_ae, ae_restrict_mem measurableSet_Ioo] with t ht htI
    rw [classicalSlope, ht, mul_div_cancel_left₀ _ (hp t (Ioo_subset_Icc_self htI)).ne']
    ring
  have hright : (∫ t in Ioo 0 A, w t * (c.value t * a * F t)) =
      a * ∫ t in Ioo 0 A, w t * f t * F t := by
    rw [← integral_const_mul]
    apply integral_congr_ae
    filter_upwards [c.value_ae] with t ht
    rw [ht]
    ring
  rw [scaled_interval_integral hA hw hp s hs,
    scaled_interval_integral hA hw hp s hs]
  simp only [RealLine.coordinate_point, hleft, hright]
  rw [heig]
  ring

theorem transverse_form_section {n : ℕ} {B : Set (Space n)}
    (WB : Weight B) {β : ℝ} {v : graph WB}
    (hv : Variational.IsEigenfunction (scalarMap WB) β v)
    {F : Space n → ℝ} {G : Space n → Space n} (hFG : HasH1Gradient B F G) :
    (∫ y, inner ℝ (gradientMap WB v y) (G y) ∂WB.measure) =
      β * ∫ y, scalarMap WB v y * F y ∂WB.measure := by
  let q : graph WB := ofHasH1Gradient WB hFG
  have h := hv.2 q
  rw [variational_energy, energy_integral, scalar_inner_integral] at h
  calc
    _ = ∫ y, inner ℝ (gradientMap WB v y) (gradientMap WB q y) ∂WB.measure := by
      apply integral_congr_ae
      filter_upwards [gradient_ofHasH1Gradient WB hFG] with y hy
      rw [hy]
    _ = β * ∫ y, scalarMap WB v y * scalarMap WB q y ∂WB.measure := h
    _ = _ := by
      congr 1
      apply integral_congr_ae
      filter_upwards [scalar_ofHasH1Gradient WB hFG] with y hy
      rw [hy]

theorem transverse_form_section_mul {n : ℕ} {B : Set (Space n)}
    (WB : Weight B) {β : ℝ} (a : ℝ) {v : graph WB}
    (hv : Variational.IsEigenfunction (scalarMap WB) β v)
    {F : Space n → ℝ} {G : Space n → Space n} (hFG : HasH1Gradient B F G) :
    (∫ y, a * inner ℝ (gradientMap WB v y) (G y) ∂WB.measure) =
      β * ∫ y, a * (scalarMap WB v y * F y) ∂WB.measure := by
  have h := transverse_form_section WB hv hFG
  calc
    (∫ y, a * inner ℝ (gradientMap WB v y) (G y) ∂WB.measure) =
        a * ∫ y, inner ℝ (gradientMap WB v y) (G y) ∂WB.measure := by
      rw [integral_const_mul]
    _ = a * (β * ∫ y, scalarMap WB v y * F y ∂WB.measure) := by rw [h]
    _ = β * (a * ∫ y, scalarMap WB v y * F y ∂WB.measure) := by ring
    _ = _ := by rw [← integral_const_mul]

theorem productMixedVector_eigen {n : ℕ} {A α β : ℝ} {B : Set (Space n)}
    {w f g : ℝ → ℝ} (hA : 0 < A) (ho : IsOpen B)
    (hb : Bornology.IsBounded B) (hc : Convex ℝ B) (hn : B.Nonempty)
    (WI : Weight (Interval.domain A)) (WB : Weight B)
    [IsProbabilityMeasure WI.measure] [IsProbabilityMeasure WB.measure]
    (hw : ContinuousOn w (Icc 0 A)) (hp : ∀ t ∈ Icc 0 A, 0 < w t)
    (s : ℝ≥0) (hs : 0 < s)
    (hWI : WI = (Interval.continuousWeight hA w hw hp).scale s hs)
    (c : ClassicalFlux A α w f g) (hc0 : c.value 0 = 0) (hEnd : c.flux A = 0)
    (hd : SmoothGraphDensity WB) (v : graph WB)
    (hv : Variational.IsEigenfunction (scalarMap WB) β v)
    (hne : Cylinder.mixedInclusion hA ho hb hc hn (productWeight WI WB)
      (productMixedVector hA ho hb hc hn WI WB hw hp c hd v hc0) ≠ 0) :
    Variational.IsEigenfunction
      (Cylinder.mixedInclusion hA ho hb hc hn (productWeight WI WB)) (α + β)
      (productMixedVector hA ho hb hc hn WI WB hw hp c hd v hc0) := by
  subst WI
  let WI := (Interval.continuousWeight hA w hw hp).scale s hs
  let WP := productWeight WI WB
  let P := productMixedVector hA ho hb hc hn WI WB hw hp c hd v hc0
  change Cylinder.mixedInclusion hA ho hb hc hn WP P ≠ 0 at hne
  change Variational.IsEigenfunction (Cylinder.mixedInclusion hA ho hb hc hn WP) (α + β) P
  refine ⟨hne, ?_⟩
  intro q
  rw [Cylinder.mixed_variational_energy, energy_integral, scalar_inner_integral]
  let GP : Space (n + 1) → Space (n + 1) := gradientMap WP P.val
  let GQ : Space (n + 1) → Space (n + 1) := gradientMap WP q.val
  let UP : Space (n + 1) → ℝ := scalarMap WP P.val
  let UQ : Space (n + 1) → ℝ := scalarMap WP q.val
  let L : Space (n + 1) → ℝ := fun z =>
    Cylinder.axial n (GP z) * Cylinder.axial n (GQ z)
  let T : Space (n + 1) → ℝ := fun z =>
    inner ℝ (Cylinder.transverse n (GP z)) (Cylinder.transverse n (GQ z))
  let M : Space (n + 1) → ℝ := fun z => UP z * UQ z
  let LE : Space (n + 1) → ℝ := fun z =>
    scalarMap WB v (Cylinder.transverse n z) * classicalSlope c (Cylinder.axial n z) *
      Cylinder.axial n (GQ z)
  let TE : Space (n + 1) → ℝ := fun z =>
    c.value (Cylinder.axial n z) *
      inner ℝ (gradientMap WB v (Cylinder.transverse n z))
        (Cylinder.transverse n (GQ z))
  let ME : Space (n + 1) → ℝ := fun z =>
    c.value (Cylinder.axial n z) * scalarMap WB v (Cylinder.transverse n z) * UQ z
  have hGradRep := productGraph_gradient hA ho hb hc hn WI WB hw hp c hd v
  change GP =ᵐ[WP.measure] _ at hGradRep
  have hScalarRep := productMixedVector_scalar hA ho hb hc hn WI WB hw hp c hd v hc0
  change UP =ᵐ[WP.measure] _ at hScalarRep
  have hLrep : L =ᵐ[WP.measure] LE := by
    filter_upwards [hGradRep] with z hz
    simp only [L, LE]
    rw [hz]
    simp only [map_add, map_smul, Cylinder.axial_transverseLift,
      axial_axialGradient, smul_eq_mul, mul_zero, zero_add]
  have hTrep : T =ᵐ[WP.measure] TE := by
    filter_upwards [hGradRep] with z hz
    simp only [T, TE]
    rw [hz]
    simp only [map_add, map_smul, Cylinder.transverse_lift,
      transverse_axialGradient, smul_zero, add_zero, real_inner_smul_left]
  have hMrep : M =ᵐ[WP.measure] ME := by
    filter_upwards [hScalarRep] with z hz
    simp only [M, ME]
    rw [hz]
  have hLint : Integrable L WP.measure := by
    simpa only [L, GP, GQ, Function.comp_apply, RCLike.inner_apply, conj_trivial] using
      L2Raw.integrable_inner
        ((Cylinder.axial n).comp_memLp' (Lp.memLp (gradientMap WP q.val)))
        ((Cylinder.axial n).comp_memLp' (Lp.memLp (gradientMap WP P.val)))
  have hTint : Integrable T WP.measure :=
    L2Raw.integrable_inner
      ((Cylinder.transverse n).comp_memLp' (Lp.memLp (gradientMap WP P.val)))
      ((Cylinder.transverse n).comp_memLp' (Lp.memLp (gradientMap WP q.val)))
  have hMint : Integrable M WP.measure := by
    simpa only [M, UP, UQ, RCLike.inner_apply, conj_trivial] using
      L2Raw.integrable_inner (Lp.memLp (scalarMap WP q.val))
        (Lp.memLp (scalarMap WP P.val))
  have hLEint : Integrable LE WP.measure := hLint.congr hLrep
  have hTEint : Integrable TE WP.measure := hTint.congr hTrep
  have hMEint : Integrable ME WP.measure := hMint.congr hMrep
  have hgreen : ∀ᵐ y ∂WB.measure,
      ∀ ψ : ℝ → ℝ, AbsolutelyContinuousOnInterval ψ 0 A → ψ A = 0 →
        (∫ x in Ioo 0 A, Cylinder.axial n
            (gradientMap WP q.val (Cylinder.point n (x, y))) * ψ x) =
          -(∫ x in Ioo 0 A,
            scalarMap WP q.val (Cylinder.point n (x, y)) * deriv ψ x) :=
    WB.ae_iff.mpr (Cylinder.mixed_all_fiber_green hA ho hb hc hn WP q)
  have hLong : (∫ z, L z ∂WP.measure) = α * ∫ z, M z ∂WP.measure := by
    calc
      (∫ z, L z ∂WP.measure) = ∫ z, LE z ∂WP.measure := integral_congr_ae hLrep
      _ = ∫ y, ∫ x, LE (point n (x, y)) ∂WI.measure ∂WB.measure :=
        integral_base WI WB hLEint
      _ = ∫ y, α * ∫ x, ME (point n (x, y)) ∂WI.measure ∂WB.measure := by
        apply integral_congr_ae
        filter_upwards [hgreen] with y hy
        simpa only [LE, ME, point_axial, point_transverse, point_apply,
          cylinder_point_axial, cylinder_point_transverse, RealLine.coordinate_point,
          WI, UP, UQ] using
          scaled_classicalFlux_mixed_section hA hw hp s hs c hEnd
            (scalarMap WB v y) hy
      _ = α * ∫ y, ∫ x, ME (point n (x, y)) ∂WI.measure ∂WB.measure := by
        rw [integral_const_mul]
      _ = α * ∫ z, ME z ∂WP.measure := by rw [integral_base WI WB hMEint]
      _ = α * ∫ z, M z ∂WP.measure := by rw [integral_congr_ae hMrep.symm]
  have hsectionsBase := Cylinder.weak_pair_transverse_sections hA ho hb hc hn
    (hasH1Gradient WP q.val)
  have hsections : ∀ᵐ x ∂WI.measure, HasH1Gradient B
      (fun y => UQ (point n (x, y)))
      (fun y => Cylinder.transverse n (GQ (point n (x, y)))) := by
    apply WI.ae_iff.mpr
    simpa only [WI, Interval.domain, point_apply, UQ, GQ, RealLine.point_coordinate] using
      (RealLine.ae_coordinate.mpr hsectionsBase)
  have hTrans : (∫ z, T z ∂WP.measure) = β * ∫ z, M z ∂WP.measure := by
    calc
      (∫ z, T z ∂WP.measure) = ∫ z, TE z ∂WP.measure := integral_congr_ae hTrep
      _ = ∫ x, ∫ y, TE (point n (x, y)) ∂WB.measure ∂WI.measure :=
        integral_fiber WI WB hTEint
      _ = ∫ x, β * ∫ y, ME (point n (x, y)) ∂WB.measure ∂WI.measure := by
        apply integral_congr_ae
        filter_upwards [hsections] with x hx
        simpa only [TE, ME, point_axial, point_transverse, UQ, GQ, mul_assoc] using
          transverse_form_section_mul WB (c.value (RealLine.coordinate x)) hv hx
      _ = β * ∫ x, ∫ y, ME (point n (x, y)) ∂WB.measure ∂WI.measure := by
        rw [integral_const_mul]
      _ = β * ∫ z, ME z ∂WP.measure := by rw [integral_fiber WI WB hMEint]
      _ = β * ∫ z, M z ∂WP.measure := by rw [integral_congr_ae hMrep.symm]
  calc
    (∫ z, inner ℝ (GP z) (GQ z) ∂WP.measure) =
        ∫ z, L z + T z ∂WP.measure := by
      apply integral_congr_ae
      exact Eventually.of_forall fun z => Cylinder.inner_split n (GP z) (GQ z)
    _ = (∫ z, L z ∂WP.measure) + ∫ z, T z ∂WP.measure := integral_add hLint hTint
    _ = α * (∫ z, M z ∂WP.measure) + β * ∫ z, M z ∂WP.measure := by
      rw [hLong, hTrans]
    _ = (α + β) * ∫ z, M z ∂WP.measure := by ring

end HotSpots.ProductCylinderWeight
