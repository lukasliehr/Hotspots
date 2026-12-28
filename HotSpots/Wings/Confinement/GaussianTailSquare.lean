import HotSpots.Wings.Confinement.WeightedIntervalEntrance
import HotSpots.Wings.Confinement.AnchoredGaussianGap
import HotSpots.Wings.Confinement.GaussianWingTail

/-! Subtract the actual entrance value before applying the Gaussian gap. -/

noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 800000
open MeasureTheory Set Filter
open scoped ContDiff

namespace HotSpots.Wing

open RealLine

theorem gaussian_tail_square {a L ell r : ℝ} (ha : 0 ≤ a) (haL : a < L)
    (hell : 0 < ell) (hr : 0 < r) (hr1 : r ≤ 1) {F g : ℝ → ℝ}
    (hF : AbsolutelyContinuousOnInterval F a L)
    (hg : MemLp g 2 (volume.restrict (Ioo a L)))
    (hd : deriv F =ᵐ[volume.restrict (Ioo a L)] g) :
    (∫ x in Ioo a L, Real.exp (-ell * x ^ 2 / (2 * r)) * F x ^ 2) ≤
      (6 / Real.sqrt ell) * Real.exp (-ell * a ^ 2 / (2 * r)) * F a ^ 2 +
        (2 / ell) * ∫ x in Ioo a L, Real.exp (-ell * x ^ 2 / (2 * r)) * g x ^ 2 := by
  let w : ℝ → ℝ := fun x => Real.exp (-ell * x ^ 2 / (2 * r))
  let q : ℝ → ℝ := fun x => F x - F a
  have hw : ContinuousOn w (Icc a L) := by dsimp [w]; fun_prop
  have hFc : ContinuousOn F (Icc a L) := by simpa only [uIcc_of_le haL.le] using hF.continuousOn
  have hqac : AbsolutelyContinuousOnInterval q a L := hF.fun_sub
    (contDiff_const : ContDiff ℝ 1 (fun _ : ℝ => F a)).contDiffOn.absolutelyContinuousOnInterval
  have hq2 : MemLp q 2 (volume.restrict (Ioo a L)) :=
    continuous_memLp_interval (hFc.sub continuousOn_const)
  have hdq : deriv q =ᵐ[volume.restrict (Ioo a L)] g := by
    simpa only [q, deriv_sub_const_fun] using hd
  have hgap := anchored_gaussian_ac_gap ha haL hell hr hr1 hqac (by simp [q]) hq2 (hg.ae_eq hdq.symm)
  have hgap' : ell * (∫ x in Ioo a L, w x * q x ^ 2) ≤ ∫ x in Ioo a L, w x * g x ^ 2 := by
    have h := hgap.1.trans hgap.2
    have he : (∫ x in Ioo a L, w x * deriv q x ^ 2) = ∫ x in Ioo a L, w x * g x ^ 2 :=
      integral_congr_ae (hdq.mono fun x hx => congrArg (fun t : ℝ => w x * t ^ 2) hx)
    exact h.trans_eq he
  have hqbound : (∫ x in Ioo a L, w x * q x ^ 2) ≤ (∫ x in Ioo a L, w x * g x ^ 2) / ell :=
    (le_div_iff₀ hell).mpr (by simpa only [mul_comm] using hgap')
  have hwi : IntegrableOn w (Ioo a L) := (hw.integrableOn_compact isCompact_Icc).mono_set Ioo_subset_Icc_self
  have hqi := continuous_weight_square_integrable hw hq2
  have hfi := continuous_weight_square_integrable hw (continuous_memLp_interval hFc)
  have hbound : (∫ x in Ioo a L, w x * F x ^ 2) ≤
      2 * F a ^ 2 * (∫ x in Ioo a L, w x) + 2 * ∫ x in Ioo a L, w x * q x ^ 2 := by
    have h := setIntegral_mono_on hfi ((hwi.const_mul (2 * F a ^ 2)).add (hqi.const_mul 2))
      measurableSet_Ioo (fun x _ => by
        have hs : F x ^ 2 ≤ 2 * F a ^ 2 + 2 * q x ^ 2 := by
          dsimp [q]
          nlinarith [sq_nonneg (F x - 2 * F a)]
        have ht := mul_le_mul_of_nonneg_left hs (Real.exp_pos (-ell * x ^ 2 / (2 * r))).le
        dsimp [w] at *
        nlinarith)
    simp only [Pi.add_apply] at h
    rw [integral_add (hwi.const_mul _) (hqi.const_mul _), integral_const_mul, integral_const_mul] at h
    exact h
  have htail : (∫ x in Ioo a L, w x) ≤ (3 / Real.sqrt ell) * w a :=
    gaussian_tail_bound hell hr hr1 ha
  calc
    _ ≤ 2 * F a ^ 2 * (∫ x in Ioo a L, w x) + 2 * ∫ x in Ioo a L, w x * q x ^ 2 := hbound
    _ ≤ 2 * F a ^ 2 * ((3 / Real.sqrt ell) * w a) +
        2 * ((∫ x in Ioo a L, w x * g x ^ 2) / ell) :=
      add_le_add (mul_le_mul_of_nonneg_left htail (by positivity))
        (mul_le_mul_of_nonneg_left hqbound (by norm_num))
    _ = _ := by dsimp [w]; ring

end HotSpots.Wing
