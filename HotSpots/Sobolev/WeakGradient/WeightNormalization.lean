import HotSpots.Sobolev.WeakGradient.WeightedMeasure

/-! Positive rescaling and actual probability normalization of bounded weights. -/

noncomputable section
set_option autoImplicit false
open MeasureTheory Filter Set
open scoped NNReal ENNReal

namespace HotSpots.BoundedWeight

variable {α : Type*} [MeasurableSpace α] {μ : Measure α} (w : BoundedWeight μ)

def scale (c : ℝ≥0) (hc : 0 < c) : BoundedWeight μ where
  density x := c * w.density x
  measurable := aemeasurable_const.mul w.measurable
  lower := c * w.lower
  upper := c * w.upper
  lower_pos := mul_pos hc w.lower_pos
  lower_bound := w.lower_bound.mono fun _ hx => mul_le_mul_of_nonneg_left hx zero_le
  upper_bound := w.upper_bound.mono fun _ hx => mul_le_mul_of_nonneg_left hx zero_le

theorem measure_scale (c : ℝ≥0) (hc : 0 < c) :
    (w.scale c hc).measure = (c : ℝ≥0∞) • w.measure := by
  ext s hs
  simp only [measure, scale, withDensity_apply _ hs, Measure.smul_apply,
    smul_eq_mul, ENNReal.coe_mul]
  exact lintegral_const_mul' _ _ ENNReal.coe_ne_top

theorem integral_scale {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    (c : ℝ≥0) (hc : 0 < c) (f : α → F) :
    (∫ x, f x ∂(w.scale c hc).measure) = (c : ℝ) • ∫ x, f x ∂w.measure := by
  rw [w.measure_scale, integral_smul_measure]
  rfl

theorem measure_ne_zero (hμ : μ ≠ 0) : w.measure ≠ 0 := by
  intro hz
  apply hμ
  apply Measure.measure_univ_eq_zero.mp
  apply w.base_absolutelyContinuous
  simp [hz]

theorem mass_ne_zero (hμ : μ ≠ 0) : w.measure univ ≠ 0 :=
  fun h => w.measure_ne_zero hμ (Measure.measure_univ_eq_zero.mp h)

theorem mass_lt_top [IsFiniteMeasure μ] : w.measure univ < ⊤ := by
  apply lt_of_le_of_lt (w.measure_le_upper univ)
  simp only [Measure.smul_apply, smul_eq_mul]
  exact ENNReal.mul_lt_top ENNReal.coe_lt_top (measure_lt_top μ univ)

instance finiteMeasure [IsFiniteMeasure μ] : IsFiniteMeasure w.measure :=
  ⟨w.mass_lt_top⟩

/-- Normalize the actual finite positive mass, not a formal probability-law assumption. -/
def normalize [IsFiniteMeasure μ] (hμ : μ ≠ 0) : BoundedWeight μ :=
  w.scale (w.measure univ).toNNReal⁻¹
    (inv_pos.mpr (ENNReal.toNNReal_pos (w.mass_ne_zero hμ) w.mass_lt_top.ne))

theorem measure_normalize [IsFiniteMeasure μ] (hμ : μ ≠ 0) :
    (w.normalize hμ).measure = (w.measure univ)⁻¹ • w.measure := by
  rw [normalize, measure_scale]
  congr 1
  rw [ENNReal.coe_inv, ENNReal.coe_toNNReal w.mass_lt_top.ne]
  exact (ENNReal.toNNReal_pos (w.mass_ne_zero hμ) w.mass_lt_top.ne).ne'

instance probabilityMeasure_normalize [IsFiniteMeasure μ] (hμ : μ ≠ 0) :
    IsProbabilityMeasure (w.normalize hμ).measure where
  measure_univ := by
    rw [w.measure_normalize, Measure.smul_apply, smul_eq_mul,
      ENNReal.inv_mul_cancel (w.mass_ne_zero hμ) w.mass_lt_top.ne]

end HotSpots.BoundedWeight
