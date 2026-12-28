import HotSpots.Core.Normalization.IntervalContinuousSobolev
import HotSpots.Core.Interval.WeightedGraphNormBound
import HotSpots.Core.Interval.IntervalMixedSpace

/-! A uniform weighted fiber estimate using the actual weak derivative. -/
noncomputable section
set_option autoImplicit false
open MeasureTheory Set Filter

namespace HotSpots.BoundedWeight
theorem integral_sq_lower_of_bound {α : Type*} [MeasurableSpace α] {μ : Measure α}
    (w : BoundedWeight μ) {c : ℝ} (hd : ∀ᵐ x ∂μ, c ≤ (w.density x : ℝ))
    {f : α → ℝ} (hf : MemLp f 2 μ) :
    c * (∫ x, f x ^ 2 ∂μ) ≤ ∫ x, f x ^ 2 ∂w.measure := by
  have hn : ‖hf.toLp f‖ ^ 2 = ∫ x, f x ^ 2 ∂μ := by
    rw [l2_norm_sq_integral]
    apply integral_congr_ae
    filter_upwards [hf.coeFn_toLp] with x hx
    rw [hx, Real.norm_eq_abs, sq_abs]
  have hw : ‖w.fromBase ℝ (hf.toLp f)‖ ^ 2 = ∫ x, f x ^ 2 ∂w.measure := by
    rw [l2_norm_sq_integral]
    apply integral_congr_ae
    filter_upwards [w.fromBase_ae ℝ (hf.toLp f), w.ae_iff.mpr hf.coeFn_toLp] with x hx hf'
    rw [hx, hf', Real.norm_eq_abs, sq_abs]
  simpa only [hn, hw] using w.norm_fromBase_lower_of_bound c hd (hf.toLp f)
end HotSpots.BoundedWeight

namespace HotSpots.RealLine
theorem continuous_weak_pair_weighted_square {A c : ℝ} (hA : 0 < A)
    (W : WeightedSobolev.Weight (HotSpots.Interval.domain A)) (hc : 0 < c)
    (hd : ∀ᵐ z ∂volume.restrict (HotSpots.Interval.domain A), c ≤ (W.density z : ℝ))
    {f g : ℝ → ℝ} (hf : ContinuousOn f (Icc 0 A)) (hw : HasWeakDerivative (Ioo 0 A) f g)
    {x : ℝ} (hx : x ∈ Icc 0 A) :
    f x ^ 2 ≤ ((2 / A + 2 * A) / c) *
      ((∫ z, f (coordinate z) ^ 2 ∂W.measure) + (∫ z, g (coordinate z) ^ 2 ∂W.measure)) := by
  have h₁ := W.integral_sq_lower_of_bound hd (hw.1.comp_measurePreserving (coordinate_restrict (Ioo 0 A)))
  have h₂ := W.integral_sq_lower_of_bound hd (hw.2.1.comp_measurePreserving (coordinate_restrict (Ioo 0 A)))
  change c * (∫ z in coordinate ⁻¹' Ioo 0 A, f (coordinate z) ^ 2) ≤ _ at h₁
  change c * (∫ z in coordinate ⁻¹' Ioo 0 A, g (coordinate z) ^ 2) ≤ _ at h₂
  rw [integral_coordinate (Ioo 0 A) (fun t => f t ^ 2)] at h₁
  rw [integral_coordinate (Ioo 0 A) (fun t => g t ^ 2)] at h₂
  have hh := continuous_weak_pair_square hA hf hw hx
  have hK : 0 ≤ 2 / A + 2 * A := by positivity
  rw [div_mul_eq_mul_div]
  apply (le_div_iff₀ hc).mpr
  have hs := mul_le_mul_of_nonneg_left (add_le_add h₁ h₂) hK
  have ht := mul_le_mul_of_nonneg_right hh hc.le
  dsimp only [Function.comp_apply] at hs
  nlinarith
end HotSpots.RealLine
