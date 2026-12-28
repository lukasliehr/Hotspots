import HotSpots.Sobolev.Interval.IntervalBounds
import HotSpots.Sobolev.WeakGradient.WeightedMeasure

/-! The one-dimensional H1 supremum estimate for a specified continuous representative. -/
noncomputable section
set_option autoImplicit false
open MeasureTheory Set Filter
namespace HotSpots.RealLine

theorem continuous_weak_pair_pointwise {A : ℝ} (hA : 0 < A) {f g : ℝ → ℝ}
    (hf : ContinuousOn f (Icc 0 A)) (hw : HasWeakDerivative (Ioo 0 A) f g)
    {x : ℝ} (hx : x ∈ Icc 0 A) :
    ‖f x‖ ≤ (Real.sqrt A)⁻¹ * ‖hw.1.toLp f‖ + Real.sqrt A * ‖hw.2.1.toLp g‖ := by
  obtain ⟨F, hFac, he, hd⟩ := exists_ac_representative hA hw
  have hF : MemLp F 2 (volume.restrict (Ioo 0 A)) := hw.1.ae_eq he.symm
  have hc : ContinuousOn F (Icc 0 A) := by
    simpa only [uIcc_of_le hA.le] using hFac.continuousOn
  have heq := continuous_representative_unique hA hc hf he
  have hn : ‖hF.toLp F‖ = ‖hw.1.toLp f‖ := by
    rw [Lp.norm_toLp, Lp.norm_toLp, eLpNorm_congr_ae he]
  have hh := ac_supremum_le hA hFac hF hw.2.1 (hd.mono fun _ hh => hh.deriv) hx
  rwa [heq hx, hn] at hh

theorem continuous_weak_pair_square {A : ℝ} (hA : 0 < A) {f g : ℝ → ℝ}
    (hf : ContinuousOn f (Icc 0 A)) (hw : HasWeakDerivative (Ioo 0 A) f g)
    {x : ℝ} (hx : x ∈ Icc 0 A) :
    f x ^ 2 ≤ (2 / A + 2 * A) *
      ((∫ t in Ioo 0 A, f t ^ 2) + (∫ t in Ioo 0 A, g t ^ 2)) := by
  have hb := continuous_weak_pair_pointwise hA hf hw hx
  have hnorm (k : ℝ → ℝ) (hk : MemLp k 2 (volume.restrict (Ioo 0 A))) :
      ‖hk.toLp k‖ ^ 2 = ∫ t in Ioo 0 A, k t ^ 2 := by
    rw [BoundedWeight.l2_norm_sq_integral]
    apply integral_congr_ae
    filter_upwards [hk.coeFn_toLp] with t ht
    rw [ht, Real.norm_eq_abs, sq_abs]
  have hs : 0 < Real.sqrt A := Real.sqrt_pos.mpr hA
  have hsq := (sq_le_sq₀ (norm_nonneg (f x)) (by positivity)).mpr hb
  have htwo : ((Real.sqrt A)⁻¹ * ‖hw.1.toLp f‖ + Real.sqrt A * ‖hw.2.1.toLp g‖) ^ 2 ≤
      2 * (Real.sqrt A)⁻¹ ^ 2 * ‖hw.1.toLp f‖ ^ 2 + 2 * Real.sqrt A ^ 2 * ‖hw.2.1.toLp g‖ ^ 2 := by
    nlinarith [sq_nonneg ((Real.sqrt A)⁻¹ * ‖hw.1.toLp f‖ - Real.sqrt A * ‖hw.2.1.toLp g‖)]
  have hb' := hsq.trans htwo
  rw [inv_pow, Real.sq_sqrt hA.le, Real.norm_eq_abs, sq_abs, hnorm f hw.1, hnorm g hw.2.1] at hb'
  have hIf : 0 ≤ ∫ t in Ioo 0 A, f t ^ 2 := integral_nonneg fun _ => sq_nonneg _
  have hIg : 0 ≤ ∫ t in Ioo 0 A, g t ^ 2 := integral_nonneg fun _ => sq_nonneg _
  have hcross₁ := mul_nonneg (div_nonneg (by norm_num : (0 : ℝ) ≤ 2) hA.le) hIg
  have hcross₂ := mul_nonneg (mul_nonneg (by norm_num : (0 : ℝ) ≤ 2) hA.le) hIf
  rw [div_eq_mul_inv] at hcross₁ ⊢
  nlinarith

end HotSpots.RealLine
