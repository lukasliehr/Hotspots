import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv

/-! The scalar differential inequality behind Nash smoothing, on positive
times only. No initial value at time zero is required. -/

noncomputable section
set_option autoImplicit false
open Set Filter
open scoped Topology

namespace HotSpots.Nash

theorem inverse_power_derivative_lower {y : ℝ → ℝ} {c α r : ℝ}
    (hα : 0 < α) (hyr : 0 < y r) (hd : DifferentiableAt ℝ y r)
    (hdy : deriv y r ≤ -c * y r ^ (1 + α)) :
    α * c ≤ deriv (fun x => y x ^ (-α)) r := by
  have hp : y r ^ (1 + α) * y r ^ (-α - 1) = 1 := by
    rw [← Real.rpow_add hyr, show (1 + α) + (-α - 1) = 0 by ring, Real.rpow_zero]
  have hm : (-α) * y r ^ (-α - 1) ≤ 0 :=
    mul_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr hα.le) (Real.rpow_nonneg hyr.le _)
  have hb := mul_le_mul_of_nonpos_right hdy hm
  have he : (-c * y r ^ (1 + α)) * ((-α) * y r ^ (-α - 1)) = α * c := by
    calc
      _ = (α * c) * (y r ^ (1 + α) * y r ^ (-α - 1)) := by ring
      _ = _ := by rw [hp, mul_one]
  rw [he] at hb
  rw [(hd.hasDerivAt.rpow_const (p := -α) (Or.inl hyr.ne')).deriv]
  simpa only [mul_assoc] using hb

theorem decay {y : ℝ → ℝ} {c α : ℝ} (hc : 0 < c) (hα : 0 < α)
    (hy : ∀ r, 0 < r → 0 ≤ y r) (hd : ∀ r, 0 < r → DifferentiableAt ℝ y r)
    (hdy : ∀ r, 0 < r → deriv y r ≤ -c * y r ^ (1 + α)) {t : ℝ} (ht : 0 < t) :
    y t ≤ (α * c * t) ^ (-1 / α) := by
  have hanti : AntitoneOn y (Ioi 0) := by
    apply antitoneOn_of_deriv_nonpos (convex_Ioi 0)
      (fun r hr => (hd r hr).continuousAt.continuousWithinAt)
    · intro r hr
      exact (hd r (interior_subset hr)).differentiableWithinAt
    · intro r hr
      have hr0 : 0 < r := interior_subset hr
      exact (hdy r hr0).trans (mul_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr hc.le)
        (Real.rpow_nonneg (hy r hr0) _))
  by_cases hzero : y t = 0
  · rw [hzero]
    exact Real.rpow_nonneg (by positivity) _
  have hyt : 0 < y t := lt_of_le_of_ne (hy t ht) (Ne.symm hzero)
  have hgrowth (s : ℝ) (hs : 0 < s) (hst : s ≤ t) :
      (α * c) * (t - s) ≤ y t ^ (-α) - y s ^ (-α) := by
    have hp (r : ℝ) (hr : r ∈ Icc s t) : 0 < y r :=
      hyt.trans_le (hanti (hs.trans_le hr.1) ht hr.2)
    have hzd (r : ℝ) (hr : r ∈ Icc s t) :
        HasDerivAt (fun x => y x ^ (-α)) (deriv y r * (-α) * y r ^ (-α - 1)) r :=
      (hd r (hs.trans_le hr.1)).hasDerivAt.rpow_const (Or.inl (hp r hr).ne')
    apply (convex_Icc s t).mul_sub_le_image_sub_of_le_deriv
      (fun r hr => (hzd r hr).continuousAt.continuousWithinAt)
      (fun r hr => (hzd r (interior_subset hr)).differentiableAt.differentiableWithinAt)
      (fun r hr => inverse_power_derivative_lower hα (hp r (interior_subset hr))
        (hd r (hs.trans_le (interior_subset hr).1)) (hdy r (hs.trans_le (interior_subset hr).1)))
      s (left_mem_Icc.mpr hst) t (right_mem_Icc.mpr hst) hst
  have hlim : Tendsto (fun s : ℝ => (α * c) * (t - s)) (𝓝[>] (0 : ℝ)) (𝓝 (α * c * t)) := by
    have hcont : Continuous (fun s : ℝ => (α * c) * (t - s)) := by fun_prop
    simpa only [sub_zero] using (hcont.tendsto 0).mono_left nhdsWithin_le_nhds
  have hpow : α * c * t ≤ y t ^ (-α) := by
    apply le_of_tendsto hlim
    filter_upwards [self_mem_nhdsWithin, nhdsWithin_le_nhds (eventually_lt_nhds ht)] with s hs hst
    have hg := hgrowth s hs hst.le
    have hz := Real.rpow_nonneg (hy s hs) (-α)
    linarith
  have hlast := Real.rpow_le_rpow_of_nonpos (mul_pos (mul_pos hα hc) ht) hpow
    (div_nonpos_of_nonpos_of_nonneg (by norm_num : (-1 : ℝ) ≤ 0) hα.le)
  rw [← Real.rpow_mul hyt.le, show (-α) * (-1 / α) = 1 by field_simp, Real.rpow_one] at hlast
  exact hlast

end HotSpots.Nash
