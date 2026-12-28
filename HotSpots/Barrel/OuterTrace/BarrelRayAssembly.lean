import HotSpots.Barrel.RadialSpectrum.BarrelProfileAssembly
import HotSpots.Barrel.Angular.BarrelL2Components

/-! The actual unaveraged normalized rays, with the radius variable first.
Their product measure is transported to the original weighted barrel. -/
noncomputable section
set_option autoImplicit false
open MeasureTheory Set Filter
open scoped ENNReal

namespace HotSpots.Barrel

def rayParameterMeasure {k : ℕ} (p : ℕ) (D : Set (Space k))
    (R : Space k → ℝ) (w : Space k → ℝ≥0∞) :
    Measure (Space k × Polar.UnitSphere p) :=
  (profileBaseProbability p D R w).prod (Polar.sphereProbability p)

instance rayParameterMeasure_sFinite {k : ℕ} (p : ℕ) (D : Set (Space k))
    (R : Space k → ℝ) (w : Space k → ℝ≥0∞) :
    SFinite (rayParameterMeasure p D R w) := by
  unfold rayParameterMeasure
  infer_instance

def rayReorder (k p : ℕ) :
    (Space k × ℝ) × Polar.UnitSphere p ≃ᵐ
      ℝ × (Space k × Polar.UnitSphere p) :=
  (MeasurableEquiv.prodComm.prodCongr (MeasurableEquiv.refl _)).trans
    MeasurableEquiv.prodAssoc

theorem rayReorder_preserving {k : ℕ} (p : ℕ) [NeZero p] (D : Set (Space k))
    (R : Space k → ℝ) (w : Space k → ℝ≥0∞) :
    MeasurePreserving (rayReorder k p)
      (((profileBaseProbability p D R w).prod (beta p)).prod (Polar.sphereProbability p))
      ((beta p).prod (rayParameterMeasure p D R w)) :=
  (measurePreserving_prodAssoc (beta p) (profileBaseProbability p D R w)
    (Polar.sphereProbability p)).comp
      (Measure.measurePreserving_swap.prod (MeasurePreserving.id _))

def rayAssembly {k p : ℕ} (D : Set (Space k)) (R : Space k → ℝ)
    (z : ℝ × (Space k × Polar.UnitSphere p)) : Space (k + p) :=
  (coordinates k p).symm
    (z.2.1, (interiorRadius D R z.2.1 * z.1) • (z.2.2 : Space p))

theorem rayAssembly_apply {k p : ℕ} {D : Set (Space k)} {R : Space k → ℝ}
    {x : Space k} (hx : x ∈ D) (s : ℝ) (θ : Polar.UnitSphere p) :
    rayAssembly D R (s, (x, θ)) =
      (coordinates k p).symm (x, (R x * s) • (θ : Space p)) := by
  simp only [rayAssembly, interiorRadius_eq hx]

def rayVelocity {k p : ℕ} (D : Set (Space k)) (R : Space k → ℝ)
    (z : ℝ × (Space k × Polar.UnitSphere p)) : Space (k + p) :=
  fiberInclusion k p (interiorRadius D R z.2.1 • (z.2.2 : Space p))

variable {k p : ℕ} {D : Set (Space k)} {R : Space k → ℝ}
  (ho : IsOpen D) (hR : ContinuousOn R (closure D))

include ho hR in
theorem rayAssembly_measurable : Measurable (rayAssembly (p := p) D R) :=
  (coordinates k p).symm.continuous.measurable.comp
    (measurable_snd.fst.prodMk
      (((interiorRadius_measurable ho hR).comp measurable_snd.fst).mul measurable_fst |>.smul
        (measurable_subtype_coe.comp measurable_snd.snd)))

include ho hR in
theorem rayVelocity_measurable : Measurable (rayVelocity (p := p) D R) :=
  (fiberInclusion k p).continuous.measurable.comp
    (((interiorRadius_measurable ho hR).comp measurable_snd.fst).smul
      (measurable_subtype_coe.comp measurable_snd.snd))

include ho in
theorem rayParameter_ae_base (w : Space k → ℝ≥0∞) :
    ∀ᵐ y ∂rayParameterMeasure p D R w, y.1 ∈ D :=
  Measure.quasiMeasurePreserving_fst.ae
    (profileBaseProbability_ae_base p ho.measurableSet R w)

include ho in
theorem ray_ae_region (hp : 0 < p) (w : Space k → ℝ≥0∞) :
    ∀ᵐ z ∂(beta p).prod (rayParameterMeasure p D R w),
      z.1 ∈ Ioo (0 : ℝ) 1 ∧ z.2.1 ∈ D := by
  let : NeZero p := ⟨hp.ne'⟩
  exact (Measure.quasiMeasurePreserving_fst.ae (beta_ae_unit hp)).and
    (Measure.quasiMeasurePreserving_snd.ae (rayParameter_ae_base ho w))

include ho hR in
theorem rayAssembly_preserving [NeZero p] (hp : 0 < p)
    (hpos : ∀ x ∈ D, 0 < R x) {w : Space k → ℝ≥0∞} (hw : Measurable w)
    [IsProbabilityMeasure (weightedVolume p D R w)] :
    MeasurePreserving (rayAssembly (p := p) D R)
      ((beta p).prod (rayParameterMeasure p D R w)) (weightedVolume p D R w) := by
  have hi := MeasurePreserving.symm (rayReorder k p) (rayReorder_preserving p D R w)
  have hm := (profileAssembly_preserving hp ho hR hpos hw).comp hi
  have he : rayAssembly (p := p) D R =ᵐ[(beta p).prod (rayParameterMeasure p D R w)]
      profileAssembly D R ∘ (rayReorder k p).symm := by
    filter_upwards [ray_ae_region ho hp w] with z hz
    have ha := profileAssembly_apply
      (q := ((z.2.1, z.1), z.2.2)) hz.2 (mul_pos (hpos _ hz.2) hz.1.1)
    change rayAssembly D R z = profileAssembly D R ((z.2.1, z.1), z.2.2)
    rw [ha]
    simp only [rayAssembly, interiorRadius_eq hz.2]
  refine ⟨rayAssembly_measurable ho hR, ?_⟩
  exact (Measure.map_congr he).trans hm.map_eq


include ho hR in
theorem rayParameter_isProbability [NeZero p] (hp : 0 < p)
    (hpos : ∀ x ∈ D, 0 < R x) {w : Space k → ℝ≥0∞} (hw : Measurable w)
    [IsProbabilityMeasure (weightedVolume p D R w)] :
    IsProbabilityMeasure (rayParameterMeasure p D R w) := by
  have h := rayAssembly_preserving ho hR hp hpos hw
  have hm := congrArg (fun μ : Measure (Space (k + p)) => μ univ) h.map_eq
  rw [Measure.map_apply h.measurable MeasurableSet.univ] at hm
  simp only [preimage_univ, measure_univ] at hm
  rw [← univ_prod_univ, Measure.prod_prod, measure_univ, one_mul] at hm
  exact ⟨hm⟩

include ho hR in
theorem rayAssembly_integral [NeZero p] (hp : 0 < p)
    (hpos : ∀ x ∈ D, 0 < R x) {w : Space k → ℝ≥0∞} (hw : Measurable w)
    [IsProbabilityMeasure (weightedVolume p D R w)]
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {f : Space (k + p) → E} (hf : AEStronglyMeasurable f (weightedVolume p D R w)) :
    (∫ z, f (rayAssembly D R z) ∂(beta p).prod (rayParameterMeasure p D R w)) =
      ∫ x, f x ∂weightedVolume p D R w := by
  have h := rayAssembly_preserving ho hR hp hpos hw
  have hm : AEStronglyMeasurable f
      (Measure.map (rayAssembly D R) ((beta p).prod (rayParameterMeasure p D R w))) := by
    rwa [h.map_eq]
  have hi := integral_map h.measurable.aemeasurable hm
  rw [h.map_eq] at hi
  exact hi.symm

theorem fiberInclusion_norm (k p : ℕ) (v : Space p) :
    ‖fiberInclusion k p v‖ = ‖v‖ := by
  have h := coordinates_norm_square k p (fiberInclusion k p v)
  rw [fiberInclusion_coordinates, norm_zero, zero_pow (by decide), zero_add] at h
  nlinarith [norm_nonneg (fiberInclusion k p v), norm_nonneg v]

theorem rayVelocity_norm (hpos : ∀ x ∈ D, 0 < R x)
    (z : ℝ × (Space k × Polar.UnitSphere p)) :
    ‖rayVelocity D R z‖ = interiorRadius D R z.2.1 := by
  rw [rayVelocity, fiberInclusion_norm, norm_smul, Real.norm_eq_abs,
    abs_of_pos (interiorRadius_pos hpos _),
    mem_sphere_zero_iff_norm.mp z.2.2.2, mul_one]

theorem rayVelocity_inner (z : ℝ × (Space k × Polar.UnitSphere p))
    (v : Space (k + p)) :
    inner ℝ (rayVelocity D R z) v =
      interiorRadius D R z.2.1 * inner ℝ (fiberMap k p v) (z.2.2 : Space p) := by
  rw [rayVelocity, fiberInclusion_inner, real_inner_smul_left, real_inner_comm]

end HotSpots.Barrel
