import HotSpots.Foundations.RelativeL2Change

/-! Exact differences of integrals against two actual bounded weights. -/
noncomputable section
set_option autoImplicit false
open MeasureTheory Set Filter

namespace HotSpots.BoundedWeight

variable {α E : Type*} [MeasurableSpace α] {μ : Measure α}
  [NormedAddCommGroup E] [InnerProductSpace ℝ E] (W V : BoundedWeight μ)

omit [InnerProductSpace ℝ E] in
theorem memLp_changed (f : Lp E 2 W.measure) : MemLp (f : α → E) 2 V.measure :=
  V.memLp_iff.mpr (W.memLp_iff.mp (Lp.memLp f))

theorem inner_integrable_changed (f g : Lp E 2 W.measure) :
    Integrable (fun x => inner ℝ (f x) (g x)) V.measure := by
  have hf := W.memLp_changed V f
  have hg := W.memLp_changed V g
  exact (hf.norm.integrable_mul hg.norm).mono' (hf.1.inner hg.1)
    (Eventually.of_forall fun x => norm_inner_le_norm (f x) (g x))

theorem integral_difference {F : α → ℝ} (hW : Integrable F W.measure) (hV : Integrable F V.measure) :
    (∫ x, F x ∂V.measure) - ∫ x, F x ∂W.measure =
      ∫ x, ((V.density x : ℝ) - (W.density x : ℝ)) * F x ∂μ := by
  have hiW : Integrable (fun x => (W.density x : ℝ) * F x) μ :=
    (integrable_withDensity_iff_integrable_coe_smul₀ W.measurable).mp hW
  have hiV : Integrable (fun x => (V.density x : ℝ) * F x) μ :=
    (integrable_withDensity_iff_integrable_coe_smul₀ V.measurable).mp hV
  rw [V.integral_density, W.integral_density]
  change (∫ x, (V.density x : ℝ) * F x ∂μ) - (∫ x, (W.density x : ℝ) * F x ∂μ) = _
  rw [← integral_sub hiV hiW]
  apply integral_congr_ae
  exact Eventually.of_forall fun x => (sub_mul _ _ _).symm

end HotSpots.BoundedWeight
