import Mathlib.MeasureTheory.Measure.WithDensity
import Mathlib.Tactic

/-! Pushforward commutes with actual finite-mass normalization; constant
volume factors cancel before comparing probability densities. -/

noncomputable section
set_option autoImplicit false
open MeasureTheory Set
open scoped ENNReal

namespace HotSpots.MeasureProbability

theorem map_normalized_of_scaled {α β : Type*} [MeasurableSpace α] [MeasurableSpace β]
    (μ : Measure α) (ν : Measure β) {f : α → β} (hf : Measurable f)
    {c : ℝ≥0∞} (hc : c ≠ 0) (hc_top : c ≠ ∞) (hmap : μ.map f = c • ν) :
    ((μ univ)⁻¹ • μ).map f = (ν univ)⁻¹ • ν := by
  have hm : μ univ = c * ν univ := by
    have h := congrArg (fun m : Measure β => m univ) hmap
    simpa only [Measure.map_apply hf MeasurableSet.univ, preimage_univ,
      Measure.smul_apply, smul_eq_mul] using h
  rw [Measure.map_smul, hmap, hm, smul_smul, ENNReal.mul_inv (Or.inl hc) (Or.inl hc_top)]
  have he : c⁻¹ * (ν univ)⁻¹ * c = (ν univ)⁻¹ := by
    calc
      _ = (ν univ)⁻¹ * (c⁻¹ * c) := by ac_rfl
      _ = _ := by rw [ENNReal.inv_mul_cancel hc hc_top, mul_one]
  rw [he]

end HotSpots.MeasureProbability
