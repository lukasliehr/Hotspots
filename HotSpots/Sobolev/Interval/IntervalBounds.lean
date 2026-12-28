import HotSpots.Sobolev.Interval.IntervalRepresentative
import HotSpots.Spectrum.Forms.ConstantMode

/-! The sharp elementary one-dimensional H¹ pointwise and supremum bounds. -/

noncomputable section
set_option autoImplicit false
open MeasureTheory Set Filter
open scoped Topology

namespace HotSpots.RealLine

theorem norm_integral_le_l2 {α : Type*} [MeasurableSpace α] (μ : Measure α)
    [IsFiniteMeasure μ] {f : α → ℝ} (hf : MemLp f 2 μ) :
    ‖∫ x, f x ∂μ‖ ≤ Real.sqrt (μ.real univ) * ‖hf.toLp f‖ := by
  have heq : (∫ x, f x ∂μ) = inner ℝ (FiniteMean.oneL2 μ) (hf.toLp f) := by
    rw [L2.inner_def]
    apply integral_congr_ae
    filter_upwards [FiniteMean.oneL2_ae μ, hf.coeFn_toLp] with x h1 hx
    simp [h1, hx, RCLike.inner_apply]
  have hnorm : ‖FiniteMean.oneL2 μ‖ = Real.sqrt (μ.real univ) := by
    rw [← FiniteMean.oneL2_norm_sq, Real.sqrt_sq (norm_nonneg _)]
  rw [heq]
  simpa only [hnorm] using norm_inner_le_norm (𝕜 := ℝ) (FiniteMean.oneL2 μ) (hf.toLp f)

theorem l2_norm_mono_measure {α : Type*} [MeasurableSpace α] {μ ν : Measure α}
    (hμν : μ ≤ ν) {f : α → ℝ} (hf : MemLp f 2 ν) :
    ‖(hf.mono_measure hμν).toLp f‖ ≤ ‖hf.toLp f‖ := by
  rw [Lp.norm_toLp, Lp.norm_toLp]
  exact ENNReal.toReal_mono hf.2.ne (eLpNorm_mono_measure f hμν)

theorem l2_norm_norm {α : Type*} [MeasurableSpace α] {μ : Measure α}
    {f : α → ℝ} (hf : MemLp f 2 μ) :
    ‖hf.norm.toLp (fun x => ‖f x‖)‖ = ‖hf.toLp f‖ := by
  rw [Lp.norm_toLp, Lp.norm_toLp, eLpNorm_norm]

theorem ac_sub_eq_integral {A : ℝ} (hA : 0 ≤ A) {f g : ℝ → ℝ}
    (hf : AbsolutelyContinuousOnInterval f 0 A)
    (hd : deriv f =ᵐ[volume.restrict (Ioo 0 A)] g)
    {x y : ℝ} (hx : x ∈ Icc 0 A) (hy : y ∈ Icc 0 A) (hxy : x ≤ y) :
    f y - f x = ∫ t in Ioo x y, g t := by
  have hsub : uIcc x y ⊆ uIcc 0 A := by
    rw [uIcc_of_le hA]
    exact uIcc_subset_Icc hx hy
  rw [← (hf.mono hsub).integral_deriv_eq_sub, intervalIntegral_eq_setIntegral hxy]
  apply integral_congr_ae
  exact hd.filter_mono (ae_mono (Measure.restrict_mono_set volume (Ioo_subset_Ioo hx.1 hy.2)))

theorem ac_pointwise_le {A : ℝ} (hA : 0 ≤ A) {f g : ℝ → ℝ}
    (hf : AbsolutelyContinuousOnInterval f 0 A)
    (hg : MemLp g 2 (volume.restrict (Ioo 0 A)))
    (hd : deriv f =ᵐ[volume.restrict (Ioo 0 A)] g)
    {x y : ℝ} (hx : x ∈ Icc 0 A) (hy : y ∈ Icc 0 A) :
    ‖f x - f y‖ ≤ Real.sqrt |x - y| * ‖hg.toLp g‖ := by
  wlog hxy : x ≤ y generalizing x y
  · have hi := this hy hx (le_of_not_ge hxy)
    simpa only [norm_sub_rev, abs_sub_comm] using hi
  have hμ := Measure.restrict_mono_set volume (Ioo_subset_Ioo hx.1 hy.2)
  have hg' := hg.mono_measure hμ
  rw [norm_sub_rev, ac_sub_eq_integral hA hf hd hx hy hxy]
  have hm : (volume.restrict (Ioo x y)).real univ = y - x := by
    simp [Measure.real, Real.volume_Ioo, ENNReal.toReal_ofReal (sub_nonneg.mpr hxy)]
  calc
    _ ≤ Real.sqrt ((volume.restrict (Ioo x y)).real univ) * ‖hg'.toLp g‖ :=
      norm_integral_le_l2 _ hg'
    _ ≤ Real.sqrt (y - x) * ‖hg.toLp g‖ := by
      rw [hm]
      exact mul_le_mul_of_nonneg_left (l2_norm_mono_measure hμ hg) (Real.sqrt_nonneg _)
    _ = _ := by rw [abs_sub_comm, abs_of_nonneg (sub_nonneg.mpr hxy)]

theorem ac_supremum_le {A : ℝ} (hA : 0 < A) {f g : ℝ → ℝ}
    (hf : AbsolutelyContinuousOnInterval f 0 A)
    (hf₂ : MemLp f 2 (volume.restrict (Ioo 0 A)))
    (hg₂ : MemLp g 2 (volume.restrict (Ioo 0 A)))
    (hd : deriv f =ᵐ[volume.restrict (Ioo 0 A)] g)
    {x : ℝ} (hx : x ∈ Icc 0 A) :
    ‖f x‖ ≤ (Real.sqrt A)⁻¹ * ‖hf₂.toLp f‖ + Real.sqrt A * ‖hg₂.toLp g‖ := by
  let μ : Measure ℝ := volume.restrict (Ioo 0 A)
  let C : ℝ := Real.sqrt A * ‖hg₂.toLp g‖
  have hbound (y : ℝ) (hy : y ∈ Ioo 0 A) : ‖f x‖ ≤ ‖f y‖ + C := by
    have hosc := ac_pointwise_le hA.le hf hg₂ hd hx (Ioo_subset_Icc_self hy)
    have hdist : |x - y| ≤ A := abs_le.mpr ⟨by linarith [hx.1, hy.2], by linarith [hx.2, hy.1]⟩
    have hosc' : ‖f x - f y‖ ≤ C := hosc.trans
      (mul_le_mul_of_nonneg_right (Real.sqrt_le_sqrt hdist) (norm_nonneg _))
    have ht := norm_add_le (f x - f y) (f y)
    rw [sub_add_cancel] at ht
    linarith
  have hmass : μ.real univ = A := by
    simp [μ, Measure.real, Real.volume_Ioo, ENNReal.toReal_ofReal hA.le]
  have hint : A * ‖f x‖ ≤ (∫ y, ‖f y‖ ∂μ) + A * C := by
    have hi := integral_mono_ae (integrable_const (‖f x‖))
      ((hf₂.integrable (by norm_num)).norm.add (integrable_const C))
      ((ae_restrict_mem measurableSet_Ioo).mono fun y hy => hbound y hy)
    change (∫ _y, ‖f x‖ ∂μ) ≤ ∫ y, ‖f y‖ + C ∂μ at hi
    rw [integral_add (hf₂.integrable (by norm_num)).norm (integrable_const C),
      integral_const, integral_const, smul_eq_mul, smul_eq_mul, hmass] at hi
    exact hi
  have hnorm := norm_integral_le_l2 μ hf₂.norm
  rw [l2_norm_norm hf₂, hmass, Real.norm_eq_abs,
    abs_of_nonneg (integral_nonneg fun y => norm_nonneg (f y))] at hnorm
  have hs := Real.sq_sqrt hA.le
  have hp : 0 < Real.sqrt A := Real.sqrt_pos.mpr hA
  have hinv : A * (Real.sqrt A)⁻¹ = Real.sqrt A := by
    nth_rw 1 [← hs]
    rw [pow_two, mul_assoc, mul_inv_cancel₀ hp.ne', mul_one]
  apply (mul_le_mul_iff_right₀ hA).mp
  rw [mul_add, ← mul_assoc, hinv]
  dsimp only [C] at hint
  linarith

end HotSpots.RealLine
