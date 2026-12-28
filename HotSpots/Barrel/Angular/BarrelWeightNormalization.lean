import HotSpots.Barrel.Angular.BarrelBaseWeight
import HotSpots.Sobolev.WeakGradient.WeightNormalization

/-! Actual probability normalization stays within the base-weight class;
all angular projection assertions therefore apply to the normalized measure. -/

noncomputable section
set_option autoImplicit false
open MeasureTheory Set Filter
open scoped NNReal ENNReal

namespace HotSpots.Barrel.BaseWeight

variable {k : ℕ} {D : Set (Space k)} (W : BaseWeight D)

def scale (c : ℝ≥0) (hc : 0 < c) : BaseWeight D where
  density x := c * W.density x
  measurable := measurable_const.mul W.measurable
  lower := c * W.lower
  upper := c * W.upper
  lower_pos := mul_pos hc W.lower_pos
  lower_bound := fun x hx => mul_le_mul_of_nonneg_left (W.lower_bound x hx) zero_le
  upper_bound := fun x hx => mul_le_mul_of_nonneg_left (W.upper_bound x hx) zero_le

theorem onBarrel_scale (p : ℕ) (ho : IsOpen D) {R : Space k → ℝ} (hR : ContinuousOn R (closure D))
    (c : ℝ≥0) (hc : 0 < c) :
    (W.scale c hc).onBarrel p ho hR = (W.onBarrel p ho hR).scale c hc := rfl

theorem measure_scale (p : ℕ) (ho : IsOpen D) {R : Space k → ℝ} (hR : ContinuousOn R (closure D))
    (c : ℝ≥0) (hc : 0 < c) :
    ((W.scale c hc).onBarrel p ho hR).measure = (c : ℝ≥0∞) • (W.onBarrel p ho hR).measure := by
  rw [onBarrel_scale, BoundedWeight.measure_scale]

theorem barrel_volume_ne_zero (p : ℕ) (ho : IsOpen D) {R : Space k → ℝ}
    (hR : ContinuousOn R (closure D)) (hn : (domain p D R).Nonempty) :
    volume.restrict (domain p D R) ≠ 0 := by
  intro hz
  have hm := congrArg (fun μ : Measure (Space (k + p)) => μ univ) hz
  have hp := (domain_open p ho hR).measure_pos volume hn
  simp only [Measure.restrict_apply_univ] at hm
  exact hp.ne' hm

def normalized (p : ℕ) (ho : IsOpen D) {R : Space k → ℝ} (hR : ContinuousOn R (closure D))
    (hb : Bornology.IsBounded D) (hn : (domain p D R).Nonempty) : BaseWeight D := by
  let : IsFiniteMeasure (volume.restrict (domain p D R)) :=
    ⟨by simpa using (domain_bounded p hb hR).measure_lt_top (μ := volume)⟩
  let V := W.onBarrel p ho hR
  exact W.scale (V.measure univ).toNNReal⁻¹
    (inv_pos.mpr (ENNReal.toNNReal_pos (V.mass_ne_zero (barrel_volume_ne_zero p ho hR hn)) V.mass_lt_top.ne))

theorem normalized_measure (p : ℕ) (ho : IsOpen D) {R : Space k → ℝ} (hR : ContinuousOn R (closure D))
    (hb : Bornology.IsBounded D) (hn : (domain p D R).Nonempty) :
    ((W.normalized p ho hR hb hn).onBarrel p ho hR).measure =
      ((W.onBarrel p ho hR).measure univ)⁻¹ • (W.onBarrel p ho hR).measure := by
  let : IsFiniteMeasure (volume.restrict (domain p D R)) :=
    ⟨by simpa using (domain_bounded p hb hR).measure_lt_top (μ := volume)⟩
  change ((W.onBarrel p ho hR).normalize (barrel_volume_ne_zero p ho hR hn)).measure = _
  exact BoundedWeight.measure_normalize _ _

theorem normalized_isProbability (p : ℕ) (ho : IsOpen D) {R : Space k → ℝ}
    (hR : ContinuousOn R (closure D)) (hb : Bornology.IsBounded D) (hn : (domain p D R).Nonempty) :
    IsProbabilityMeasure ((W.normalized p ho hR hb hn).onBarrel p ho hR).measure := by
  let : IsFiniteMeasure (volume.restrict (domain p D R)) :=
    ⟨by simpa using (domain_bounded p hb hR).measure_lt_top (μ := volume)⟩
  change IsProbabilityMeasure ((W.onBarrel p ho hR).normalize (barrel_volume_ne_zero p ho hR hn)).measure
  infer_instance

theorem integral_scale {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (p : ℕ) (ho : IsOpen D) {R : Space k → ℝ} (hR : ContinuousOn R (closure D))
    (c : ℝ≥0) (hc : 0 < c) (f : Space (k + p) → E) :
    (∫ z, f z ∂((W.scale c hc).onBarrel p ho hR).measure) =
      (c : ℝ) • ∫ z, f z ∂(W.onBarrel p ho hR).measure := by
  rw [onBarrel_scale]
  exact BoundedWeight.integral_scale _ c hc f

end HotSpots.Barrel.BaseWeight
