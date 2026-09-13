import HotSpots.Foundations.GaussianDomainL2

/-! An explicit Gaussian tail estimate gives the interior initial limit and,
by dominated convergence, the actual L2 initial condition. -/
noncomputable section
set_option autoImplicit false
open MeasureTheory Set Filter Metric
open scoped Topology ContDiff
namespace HotSpots.EuclideanHeat
open WeightedSobolev

theorem kernel_double_time (d : ℕ) {t : ℝ} (ht : 0 < t) (z : Space d) :
    kernel d t z = Real.exp ((d : ℝ) / 2 * Real.log 2) *
      Real.exp (-‖z‖ ^ 2 / (8 * t)) * kernel d (2 * t) z := by
  have hc : 0 < 4 * Real.pi * t := by positivity
  have h2 : 0 < 4 * Real.pi * (2 * t) := by positivity
  have hl : Real.log (4 * Real.pi * (2 * t)) = Real.log 2 + Real.log (4 * Real.pi * t) := by
    rw [show 4 * Real.pi * (2 * t) = 2 * (4 * Real.pi * t) by ring,
      Real.log_mul (by norm_num) hc.ne']
  simp only [kernel, Real.rpow_def_of_pos hc, Real.rpow_def_of_pos h2, hl]
  simp only [← Real.exp_add]
  congr 1
  field_simp
  <;> ring

theorem translated_tail_bound {d : ℕ} {t r : ℝ} (ht : 0 < t) (hr : 0 ≤ r)
    (x : Space d) {A : Set (Space d)} (hA : MeasurableSet A)
    (hAr : ∀ y ∈ A, r ≤ ‖x - y‖) :
    (∫ y in A, kernel d t (x - y)) ≤
      Real.exp ((d : ℝ) / 2 * Real.log 2) * Real.exp (-r ^ 2 / (8 * t)) := by
  let C := Real.exp ((d : ℝ) / 2 * Real.log 2) * Real.exp (-r ^ 2 / (8 * t))
  have ht2 : 0 < 2 * t := by positivity
  have hi := translated_kernel_integrable d ht2 x
  calc
    _ ≤ ∫ y in A, C * kernel d (2 * t) (x - y) := by
      apply setIntegral_mono_on (translated_kernel_integrable d ht x).integrableOn
        (hi.const_mul C).integrableOn hA
      intro y hy
      rw [kernel_double_time d ht]
      apply mul_le_mul_of_nonneg_right _ (kernel_pos d ht2 _).le
      apply mul_le_mul_of_nonneg_left _ (Real.exp_pos _).le
      apply Real.exp_le_exp.mpr
      apply div_le_div_of_nonneg_right _ (by positivity)
      nlinarith [hAr y hy, norm_nonneg (x - y)]
    _ ≤ ∫ y, C * kernel d (2 * t) (x - y) := setIntegral_le_integral
      (hi.const_mul C) (Eventually.of_forall fun y =>
        mul_nonneg (mul_pos (Real.exp_pos _) (Real.exp_pos _)).le (kernel_pos d ht2 _).le)
    _ = C := by rw [integral_const_mul, translated_kernel_mass d ht2 x, mul_one]

theorem domainIntegral_initial_error {d : ℕ} {D : Set (Space d)} (ho : IsOpen D)
    {t r : ℝ} (ht : 0 < t) (hr : 0 < r) (x : Space d) (hball : ball x r ⊆ D) :
    1 - domainIntegral D t x ≤
      Real.exp ((d : ℝ) / 2 * Real.log 2) * Real.exp (-r ^ 2 / (8 * t)) := by
  have hc := setIntegral_compl ho.measurableSet (translated_kernel_integrable d ht x)
  rw [translated_kernel_mass d ht x] at hc
  change 1 - (∫ y in D, kernel d t (x - y)) ≤ _
  rw [← hc]
  apply translated_tail_bound ht hr.le x ho.measurableSet.compl
  intro y hy
  by_contra hh
  have hm : y ∈ ball x r := by
    rw [mem_ball, dist_eq_norm, norm_sub_rev]
    exact lt_of_not_ge hh
  exact hy (hball hm)

theorem gaussian_tail_tendsto (d : ℕ) {r : ℝ} (hr : 0 < r) :
    Tendsto (fun t : ℝ => Real.exp ((d : ℝ) / 2 * Real.log 2) * Real.exp (-r ^ 2 / (8 * t)))
      (𝓝[>] 0) (𝓝 0) := by
  have hi : Tendsto (fun t : ℝ => (-r ^ 2 / 8) * t⁻¹) (𝓝[>] 0) atBot :=
    tendsto_inv_nhdsGT_zero.const_mul_atTop_of_neg (by nlinarith [sq_pos_of_pos hr])
  have hh := (Real.tendsto_exp_atBot.comp hi).const_mul (Real.exp ((d : ℝ) / 2 * Real.log 2))
  simpa only [Function.comp_def, mul_zero, div_mul_eq_div_mul_one_div, div_eq_mul_inv, mul_inv_rev, mul_assoc,
    mul_comm (8 : ℝ)⁻¹] using hh

theorem domainIntegral_tendsto_one {d : ℕ} {D : Set (Space d)} (ho : IsOpen D)
    {x : Space d} (hx : x ∈ D) :
    Tendsto (fun t => domainIntegral D t x) (𝓝[>] 0) (𝓝 1) := by
  obtain ⟨r, hr, hball⟩ := Metric.isOpen_iff.mp ho x hx
  have he : Tendsto (fun t => 1 - domainIntegral D t x) (𝓝[>] 0) (𝓝 0) := by
    apply squeeze_zero' _ _ (gaussian_tail_tendsto d hr)
    · filter_upwards [self_mem_nhdsWithin] with t ht
      exact sub_nonneg.mpr (domainIntegral_le_one D ht x)
    · filter_upwards [self_mem_nhdsWithin] with t ht
      exact domainIntegral_initial_error ho ht hr x hball
  have hh := (tendsto_const_nhds (x := (1 : ℝ))).sub he
  simpa only [sub_sub_cancel, sub_zero] using hh

theorem domainL2_tendsto_one {d : ℕ} {D : Set (Space d)} (ho : IsOpen D)
    (hb : Bornology.IsBounded D) [CompactSpace (closure D)] [IsFiniteMeasure (volume.restrict D)] :
    Tendsto (domainL2 ho hb) (𝓝[>] 0) (𝓝 (FiniteMean.oneL2 (OrdinaryNeumann.weight D).measure)) := by
  let W := OrdinaryNeumann.weight D
  have hm : W.measure = volume.restrict D := BoundedWeight.one_measure _
  have hi : Tendsto (fun t => ∫ x in D, ‖domainIntegral D t x - 1‖ ^ 2) (𝓝[>] 0) (𝓝 0) := by
    have hh := tendsto_integral_filter_of_dominated_convergence (μ := volume.restrict D) (l := 𝓝[>] (0 : ℝ))
      (F := fun t x => ‖domainIntegral D t x - 1‖ ^ 2) (f := fun _ => (0 : ℝ))
      (fun _ => (1 : ℝ)) ?_ ?_ (integrable_const _) ?_
    · simpa only [integral_zero] using hh
    · filter_upwards [self_mem_nhdsWithin] with t ht
      exact (((domainIntegral_contDiff ho hb ht).continuous.sub continuous_const).norm.pow 2).aestronglyMeasurable
    · filter_upwards [self_mem_nhdsWithin] with t ht
      exact Eventually.of_forall fun x => by
        have h0 := domainIntegral_nonneg D ht x
        have h1 := domainIntegral_le_one D ht x
        rw [Real.norm_eq_abs, abs_of_nonneg (sq_nonneg _), Real.norm_eq_abs, sq_abs]
        nlinarith
    · filter_upwards [ae_restrict_mem ho.measurableSet] with x hx
      simpa only [sub_self, norm_zero, zero_pow (by decide : (2 : ℕ) ≠ 0)] using
        ((domainIntegral_tendsto_one ho hx).sub (tendsto_const_nhds (x := (1 : ℝ)))).norm.pow 2
  have he : ∀ᶠ t in 𝓝[>] (0 : ℝ),
      ‖domainL2 ho hb t - FiniteMean.oneL2 W.measure‖ ^ 2 =
        ∫ x in D, ‖domainIntegral D t x - 1‖ ^ 2 := by
    filter_upwards [self_mem_nhdsWithin] with t ht
    rw [BoundedWeight.l2_norm_sq_integral]
    have hh : (∫ x, ‖(domainL2 ho hb t - FiniteMean.oneL2 W.measure) x‖ ^ 2 ∂W.measure) =
        ∫ x, ‖domainIntegral D t x - 1‖ ^ 2 ∂W.measure := by
      apply integral_congr_ae
      filter_upwards [Lp.coeFn_sub (domainL2 ho hb t) (FiniteMean.oneL2 W.measure),
        domainL2_ae ho hb ht, FiniteMean.oneL2_ae W.measure] with x hsub hx hone
      rw [hsub, Pi.sub_apply, hx, hone]
    rw [hh, hm]
  have hn : Tendsto (fun t => ‖domainL2 ho hb t - FiniteMean.oneL2 W.measure‖ ^ 2)
      (𝓝[>] 0) (𝓝 0) := hi.congr' (Filter.EventuallyEq.symm he)
  apply tendsto_iff_norm_sub_tendsto_zero.mpr
  have hs := hn.sqrt
  simpa only [Real.sqrt_sq (norm_nonneg _), Real.sqrt_zero] using hs

end HotSpots.EuclideanHeat
