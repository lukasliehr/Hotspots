import HotSpots.Barrel.OuterTrace.IntervalEndpointGeneral
import HotSpots.Sobolev.Interval.IntervalBounds

/-! An explicit shrinking-collar estimate for a zero endpoint. -/
noncomputable section
set_option autoImplicit false
open MeasureTheory Set Filter
open scoped Topology

namespace HotSpots.RealLine
variable {a b : ℝ} {f g : ℝ → ℝ}

theorem ac_zero_right_pointwise (hab : a ≤ b)
    (hf : AbsolutelyContinuousOnInterval f a b)
    (hg : MemLp g 2 (volume.restrict (Ioo a b)))
    (hd : deriv f =ᵐ[volume.restrict (Ioo a b)] g) (hz : f b = 0)
    {s : ℝ} (hs : s ∈ Icc a b) :
    ‖f s‖ ^ 2 ≤ (b - s) * ∫ r in Ioo a b, ‖g r‖ ^ 2 := by
  have hsub : uIcc s b ⊆ uIcc a b := by
    rw [uIcc_of_le hab]
    exact uIcc_subset_Icc hs ⟨hab, le_rfl⟩
  have hi : -f s = ∫ r in Ioo s b, g r := by
    have h := (hf.mono hsub).integral_deriv_eq_sub
    rw [intervalIntegral_eq_setIntegral hs.2, hz, zero_sub] at h
    rw [← h]
    apply integral_congr_ae
    exact ae_restrict_of_ae_restrict_of_subset (Ioo_subset_Ioo hs.1 le_rfl) hd
  have hμ : volume.restrict (Ioo s b) ≤ volume.restrict (Ioo a b) :=
    Measure.restrict_mono_set volume (Ioo_subset_Ioo hs.1 le_rfl)
  have hg' := hg.mono_measure hμ
  have hm : (volume.restrict (Ioo s b)).real univ = b - s := by
    simp [Measure.real, Real.volume_Ioo, ENNReal.toReal_ofReal (sub_nonneg.mpr hs.2)]
  have hnorm : ‖f s‖ ≤ Real.sqrt (b - s) * ‖hg.toLp g‖ := by
    calc
      ‖f s‖ = ‖∫ r in Ioo s b, g r‖ := by rw [← hi, norm_neg]
      _ ≤ Real.sqrt ((volume.restrict (Ioo s b)).real univ) * ‖hg'.toLp g‖ :=
        norm_integral_le_l2 _ hg'
      _ ≤ Real.sqrt (b - s) * ‖hg.toLp g‖ := by
        rw [hm]
        exact mul_le_mul_of_nonneg_left (l2_norm_mono_measure hμ hg) (Real.sqrt_nonneg _)
  have hsq := pow_le_pow_left₀ (norm_nonneg _) hnorm 2
  rw [mul_pow, Real.sq_sqrt (sub_nonneg.mpr hs.2),
    BoundedWeight.l2_norm_sq_integral] at hsq
  have he : (∫ x in Ioo a b, ‖hg.toLp g x‖ ^ 2) =
      ∫ x in Ioo a b, ‖g x‖ ^ 2 := by
    apply integral_congr_ae
    exact hg.coeFn_toLp.mono fun _ hx => congrArg (fun r : ℝ => ‖r‖ ^ 2) hx
  rw [he] at hsq
  exact hsq

theorem ac_zero_right_collar (hab : a ≤ b)
    (hf : AbsolutelyContinuousOnInterval f a b)
    (hg : MemLp g 2 (volume.restrict (Ioo a b)))
    (hd : deriv f =ᵐ[volume.restrict (Ioo a b)] g) (hz : f b = 0) :
    (∫ s in Ioo a b, ‖f s‖ ^ 2) ≤
      (b - a) ^ 2 * ∫ r in Ioo a b, ‖g r‖ ^ 2 := by
  have hf₂ : MemLp f 2 (volume.restrict (Ioo a b)) :=
    continuous_memLp_interval (by simpa only [uIcc_of_le hab] using hf.continuousOn)
  have hpoint : ∀ᵐ s ∂volume.restrict (Ioo a b),
      ‖f s‖ ^ 2 ≤ (b - a) * ∫ r in Ioo a b, ‖g r‖ ^ 2 := by
    filter_upwards [ae_restrict_mem measurableSet_Ioo] with s hs
    exact (ac_zero_right_pointwise hab hf hg hd hz (Ioo_subset_Icc_self hs)).trans
      (mul_le_mul_of_nonneg_right (sub_le_sub_left hs.1.le b)
        (integral_nonneg fun _ => sq_nonneg _))
  have h := integral_mono_ae hf₂.norm.integrable_sq
    (integrable_const ((b - a) * ∫ r in Ioo a b, ‖g r‖ ^ 2)) hpoint
  simpa [integral_const, Measure.real, Real.volume_Ioo,
    ENNReal.toReal_ofReal (sub_nonneg.mpr hab), pow_two, mul_assoc] using h

end HotSpots.RealLine
