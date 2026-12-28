import HotSpots.Wings.Confinement.IntervalMixedDriftGap
import HotSpots.Core.Interval.IntervalTranslation
import HotSpots.Core.SpectralGap.IntervalACWeakPair
import HotSpots.Sobolev.Cylinder.SlabFiberGreen

/-! The exact anchored Gaussian gap for all AC interval functions with zero
entrance value. No exit derivative condition is imposed. -/

noncomputable section
set_option autoImplicit false
open MeasureTheory Set Filter
open scoped Topology ContDiff

namespace HotSpots.Wing

open RealLine HotSpots.Interval WeightedSobolev

def anchoredDensity (ell r a x : ℝ) : ℝ := Real.exp (-(ell / (2 * r)) * (x + a) ^ 2)

theorem anchoredDensity_smooth (ell r a : ℝ) : ContDiff ℝ ∞ (anchoredDensity ell r a) := by
  unfold anchoredDensity
  fun_prop

theorem anchoredDensity_derivative (ell r a x : ℝ) (hr : r ≠ 0) :
    HasDerivAt (anchoredDensity ell r a)
      (-(ell / r * (x + a)) * anchoredDensity ell r a x) x := by
  convert (((((hasDerivAt_id x).add_const a).pow 2).const_mul (-(ell / (2 * r)))).exp) using 1
  · rfl
  · unfold anchoredDensity
    simp only [Pi.pow_apply, id_eq]
    field_simp [hr]
    ring

theorem anchored_gaussian_weak_gap {A a ell r : ℝ} (hA : 0 < A)
    (ha : 0 ≤ a) (hell : 0 < ell) (hr : 0 < r)
    {f g : ℝ → ℝ} (hf : HasWeakDerivative (Ioo 0 A) f g) (h0 : ZeroLeft A f) :
    ell / r * (∫ t in Ioo 0 A, anchoredDensity ell r a t * f t ^ 2) ≤
      ∫ t in Ioo 0 A, anchoredDensity ell r a t * g t ^ 2 := by
  let w := anchoredDensity ell r a
  have hw : ContDiffOn ℝ 1 w (Icc 0 A) :=
    ((anchoredDensity_smooth ell r a).of_le (by simp)).contDiffOn
  have hp : ∀ t ∈ Icc 0 A, 0 < w t := fun _ _ => Real.exp_pos _
  let W := continuousWeight hA w hw.continuousOn hp
  have hground : ell / r ≤ mixedValue hA W 0 := by
    apply mixed_ground_ge_drift hA w (fun t => ell / r * (t + a)) hw hp
      ((continuous_const.mul (continuous_id.add continuous_const)).continuousOn)
    · exact fun t _ => (anchoredDensity_derivative ell r a t hr.ne').hasDerivWithinAt
    · intro t _
      exact mul_le_mul_of_nonneg_left (le_add_of_nonneg_right ha) (div_pos hell hr).le
  let u : mixedSpace hA W := ⟨ofRealPair W hf, real_test_mem_mixed hA W hf h0⟩
  have hv := (mul_le_mul_of_nonneg_right hground (sq_nonneg ‖scalarMap W u.val‖)).trans
    (mixed_ground_lower_bound hA W u)
  have hInt := continuousWeight_integral_ambient hA w hw.continuousOn hp
  change ell / r * ‖scalarMap W (ofRealPair W hf)‖ ^ 2 ≤
    energy W (ofRealPair W hf) (ofRealPair W hf) at hv
  rw [ofRealPair_scalar_norm W w hInt hf, ofRealPair_energy W w hInt hf] at hv
  exact hv

theorem anchored_gaussian_ac_gap {a L ell r : ℝ} (ha : 0 ≤ a) (haL : a < L)
    (hell : 0 < ell) (hr : 0 < r) (hr1 : r ≤ 1) {q : ℝ → ℝ}
    (hq : AbsolutelyContinuousOnInterval q a L) (h0 : q a = 0)
    (hq2 : MemLp q 2 (volume.restrict (Ioo a L)))
    (hd2 : MemLp (deriv q) 2 (volume.restrict (Ioo a L))) :
    ell * (∫ z in Ioo a L, Real.exp (-ell * z ^ 2 / (2 * r)) * q z ^ 2) ≤
      ell / r * (∫ z in Ioo a L, Real.exp (-ell * z ^ 2 / (2 * r)) * q z ^ 2) ∧
    ell / r * (∫ z in Ioo a L, Real.exp (-ell * z ^ 2 / (2 * r)) * q z ^ 2) ≤
      ∫ z in Ioo a L, Real.exp (-ell * z ^ 2 / (2 * r)) * deriv q z ^ 2 := by
  have hweak := (weakDerivative_of_ac_deriv_interval haL.le hq hq2 hd2).translate_interval
  have hA := sub_pos.mpr haL
  have hc : ContinuousOn (fun t => q (t + a)) (Icc 0 (L - a)) := by
    have hqc : ContinuousOn q (Icc a L) := by simpa only [uIcc_of_le haL.le] using hq.continuousOn
    exact hqc.comp (continuous_id.add continuous_const).continuousOn (add_mapsTo_closed_interval a L)
  obtain ⟨F, hF, hFe, _⟩ := exists_ac_representative hA hweak
  have h0' : ZeroLeft (L - a) (fun t => q (t + a)) := by
    refine ⟨F, hF, hFe, ?_⟩
    have hFc : ContinuousOn F (Icc 0 (L - a)) := by simpa only [uIcc_of_le hA.le] using hF.continuousOn
    have he := continuous_representative_unique hA hFc hc hFe ⟨le_rfl, hA.le⟩
    simpa only [zero_add, h0] using he
  have hgap := anchored_gaussian_weak_gap hA ha hell hr hweak h0'
  have he (f : ℝ → ℝ) :
      (∫ t in Ioo 0 (L - a), anchoredDensity ell r a t * f (t + a) ^ 2) =
        ∫ z in Ioo a L, Real.exp (-ell * z ^ 2 / (2 * r)) * f z ^ 2 := by
    have hex (t : ℝ) : anchoredDensity ell r a t = Real.exp (-ell * (t + a) ^ 2 / (2 * r)) := by
      apply congrArg Real.exp
      ring
    simp only [hex]
    exact integral_add_interval haL.le (fun z => Real.exp (-ell * z ^ 2 / (2 * r)) * f z ^ 2)
  rw [he q, he (deriv q)] at hgap
  refine ⟨mul_le_mul_of_nonneg_right ?_ (integral_nonneg fun _ =>
    mul_nonneg (Real.exp_pos _).le (sq_nonneg _)), hgap⟩
  exact (le_div_iff₀ hr).mpr (mul_le_of_le_one_right hell.le hr1)

end HotSpots.Wing
