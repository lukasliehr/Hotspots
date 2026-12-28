import HotSpots.Sobolev.Approximation.L2Translation
import HotSpots.Sobolev.WeakGradient.WeightedMeasure

/-! Probability averages of translations, with an explicit L² error estimate. -/

noncomputable section
set_option autoImplicit false
open MeasureTheory Set Filter
open scoped Topology

namespace HotSpots.L2Translation

variable {d : ℕ} {E : Type*} [NormedAddCommGroup E]

def average [NormedSpace ℝ E] (ν : Measure (Space d)) (f : Space d → E) (x : Space d) : E :=
  ∫ h, f (x - h) ∂ν

variable [InnerProductSpace ℝ E] [CompleteSpace E]

omit [InnerProductSpace ℝ E] [CompleteSpace E] in
theorem difference_aestronglyMeasurable (ν : Measure (Space d)) [SFinite ν]
    (f : Lp E 2 (volume : Measure (Space d))) :
    AEStronglyMeasurable (fun p : Space d × Space d => f (p.1 - p.2) - f p.1)
      (volume.prod ν) :=
  ((Lp.memLp f).1.comp_quasiMeasurePreserving
    (quasiMeasurePreserving_sub_of_right_invariant volume ν)).sub
    ((Lp.memLp f).1.comp_quasiMeasurePreserving Measure.quasiMeasurePreserving_fst)

omit [CompleteSpace E] in
theorem translation_square_integral (f : Lp E 2 (volume : Measure (Space d))) (h : Space d) :
    (∫ x, ‖f (x - h) - f x‖ ^ 2) = ‖translate f h - f‖ ^ 2 := by
  rw [BoundedWeight.l2_norm_sq_integral]
  apply integral_congr_ae
  filter_upwards [translate_ae f h, Lp.coeFn_sub (translate f h) f] with x hx hy
  change ‖f (x - h) - f x‖ ^ 2 = ‖(translate f h - f) x‖ ^ 2
  rw [hy]
  change ‖f (x - h) - f x‖ ^ 2 = ‖translate f h x - f x‖ ^ 2
  rw [hx]

omit [InnerProductSpace ℝ E] [CompleteSpace E] in
theorem translation_square_integrable (ν : Measure (Space d)) [IsFiniteMeasure ν]
    (f : Lp E 2 (volume : Measure (Space d))) :
    Integrable (fun h => ‖translate f h - f‖ ^ 2) ν := by
  have hM : MemLp (fun h => ‖translate f h - f‖ ^ 2) 1 ν :=
    MemLp.of_bound (((translate_continuous f).sub continuous_const).norm.pow 2).aestronglyMeasurable
      ((2 * ‖f‖) ^ 2) (Eventually.of_forall fun h => by
        rw [Real.norm_eq_abs, abs_of_nonneg (sq_nonneg _)]
        exact pow_le_pow_left₀ (norm_nonneg _) (norm_translate_sub_le f h) 2)
  exact memLp_one_iff_integrable.mp hM

omit [CompleteSpace E] in
theorem difference_square_integrable (ν : Measure (Space d)) [IsFiniteMeasure ν]
    (f : Lp E 2 (volume : Measure (Space d))) :
    Integrable (fun p : Space d × Space d => ‖f (p.1 - p.2) - f p.1‖ ^ 2)
      (volume.prod ν) := by
  apply (integrable_prod_iff' ((difference_aestronglyMeasurable ν f).norm.pow 2)).mpr
  constructor
  · exact Eventually.of_forall fun h =>
      (((Lp.memLp f).comp_measurePreserving (measurePreserving_sub_right volume h)).sub
        (Lp.memLp f)).norm.integrable_sq
  · simpa only [Pi.pow_apply, Real.norm_eq_abs, abs_pow, abs_norm, translation_square_integral]
      using translation_square_integrable ν f

theorem norm_integral_sq_le {α : Type*} [MeasurableSpace α] {ν : Measure α}
    [IsProbabilityMeasure ν] {g : α → E} (hg : MemLp g 2 ν) :
    ‖∫ x, g x ∂ν‖ ^ 2 ≤ ∫ x, ‖g x‖ ^ 2 ∂ν := by
  have hc : ConvexOn ℝ univ (fun x : E => ‖x‖ ^ 2) :=
    convexOn_univ_norm.pow (fun _ _ => norm_nonneg _) 2
  exact hc.map_integral_le (continuous_norm.pow 2).continuousOn isClosed_univ
    (Eventually.of_forall fun _ => mem_univ _) (hg.integrable (by norm_num)) hg.norm.integrable_sq

theorem average_error_memLp (ν : Measure (Space d)) [IsProbabilityMeasure ν]
    (f : Lp E 2 (volume : Measure (Space d))) :
    MemLp (fun x => average ν f x - f x) 2 volume := by
  have hM := difference_aestronglyMeasurable ν f
  have hS := difference_square_integrable ν f
  have hAe : ∀ᵐ x ∂volume, MemLp (fun h => f (x - h) - f x) 2 ν := by
    filter_upwards [hM.prodMk_left, hS.prod_right_ae] with x hx hxi
    exact (memLp_two_iff_integrable_sq_norm hx).mpr hxi
  have hEq : (fun x => ∫ h, f (x - h) - f x ∂ν) =ᵐ[volume]
      (fun x => average ν f x - f x) := by
    filter_upwards [hAe] with x hx
    have hi : Integrable (fun h => f (x - h)) ν := by
      have ht : Integrable (fun h => (f (x - h) - f x) + f x) ν :=
        (hx.integrable (by norm_num)).add (integrable_const (f x))
      simpa only [sub_add_cancel] using ht
    rw [integral_sub hi (integrable_const _), integral_const]
    simp [average]
  have hJ : ∀ᵐ x ∂volume, ‖average ν f x - f x‖ ^ 2 ≤
      ∫ h, ‖f (x - h) - f x‖ ^ 2 ∂ν := by
    filter_upwards [hAe, hEq] with x hx heq
    rw [← heq]
    exact norm_integral_sq_le hx
  have hAvg := hM.integral_prod_right'.congr hEq
  apply (memLp_two_iff_integrable_sq_norm hAvg).mpr
  apply Integrable.mono' hS.integral_prod_left (hAvg.norm.pow 2)
  filter_upwards [hJ] with x hx
  simpa only [Pi.pow_apply, Real.norm_eq_abs, abs_pow, abs_norm] using hx

theorem average_error_bound (ν : Measure (Space d)) [IsProbabilityMeasure ν]
    (f : Lp E 2 (volume : Measure (Space d))) :
    (∫ x, ‖average ν f x - f x‖ ^ 2) ≤ ∫ h, ‖translate f h - f‖ ^ 2 ∂ν := by
  have hM := difference_aestronglyMeasurable ν f
  have hS := difference_square_integrable ν f
  have hb : (∫ x, ‖average ν f x - f x‖ ^ 2) ≤
      ∫ x, ∫ h, ‖f (x - h) - f x‖ ^ 2 ∂ν := by
    apply integral_mono_ae (average_error_memLp ν f).norm.integrable_sq hS.integral_prod_left
    filter_upwards [hM.prodMk_left, hS.prod_right_ae] with x hx hxi
    have hg : MemLp (fun h => f (x - h) - f x) 2 ν :=
      (memLp_two_iff_integrable_sq_norm hx).mpr hxi
    have hi : Integrable (fun h => f (x - h)) ν := by
      have ht : Integrable (fun h => (f (x - h) - f x) + f x) ν :=
        (hg.integrable (by norm_num)).add (integrable_const (f x))
      simpa only [sub_add_cancel] using ht
    have h := norm_integral_sq_le hg
    rw [integral_sub hi (integrable_const _), integral_const] at h
    simpa [average] using h
  calc
    _ ≤ _ := hb
    _ = ∫ h, (∫ x, ‖f (x - h) - f x‖ ^ 2 ∂volume) ∂ν := integral_integral_swap hS
    _ = _ := by simp only [translation_square_integral]

theorem average_error_le_of_bound (ν : Measure (Space d)) [IsProbabilityMeasure ν]
    (f : Lp E 2 (volume : Measure (Space d))) {ε : ℝ}
    (hb : ∀ᵐ h ∂ν, ‖translate f h - f‖ ≤ ε) :
    (∫ x, ‖average ν f x - f x‖ ^ 2) ≤ ε ^ 2 := by
  apply (average_error_bound ν f).trans
  calc
    _ ≤ ∫ _, ε ^ 2 ∂ν := integral_mono_ae (translation_square_integrable ν f)
      (integrable_const _) (hb.mono fun h hh => pow_le_pow_left₀ (norm_nonneg _) hh 2)
    _ = ε ^ 2 := by simp

/-- Concentration of probability measures at zero gives norm convergence of their averages. -/
theorem average_error_tendsto {ι : Type*} {l : Filter ι} (ν : ι → Measure (Space d))
    [∀ i, IsProbabilityMeasure (ν i)]
    (hs : ∀ δ : ℝ, 0 < δ → ∀ᶠ i in l, ∀ᵐ h ∂ν i, ‖h‖ ≤ δ)
    (f : Lp E 2 (volume : Measure (Space d))) :
    Tendsto (fun i => ∫ x, ‖average (ν i) f x - f x‖ ^ 2) l (𝓝 0) := by
  apply tendsto_order.mpr
  constructor
  · intro a ha
    exact Eventually.of_forall fun _ => ha.trans_le (integral_nonneg fun _ => sq_nonneg _)
  · intro b hb
    have hsqrt : 0 < Real.sqrt b / 2 := half_pos (Real.sqrt_pos.mpr hb)
    obtain ⟨δ, hδ, hsmall⟩ := uniform_small_translations f hsqrt
    filter_upwards [hs δ hδ] with i hi
    have he : (∫ x, ‖average (ν i) f x - f x‖ ^ 2) ≤ (Real.sqrt b / 2) ^ 2 :=
      average_error_le_of_bound (ν i) f (hi.mono fun h hh => (hsmall h hh).le)
    apply he.trans_lt
    nlinarith [Real.sq_sqrt hb.le]

omit [CompleteSpace E] in
theorem average_congr_ae (ν : Measure (Space d)) [SFinite ν] {f g : Space d → E}
    (hfg : f =ᵐ[volume] g) : average ν f =ᵐ[volume] average ν g := by
  have h := (quasiMeasurePreserving_sub_of_right_invariant volume ν).ae_eq hfg
  exact (Measure.ae_ae_of_ae_prod h).mono fun x hx => integral_congr_ae hx

theorem average_error_memLp_raw (ν : Measure (Space d)) [IsProbabilityMeasure ν]
    {f : Space d → E} (hf : MemLp f 2 volume) :
    MemLp (fun x => average ν f x - f x) 2 volume :=
  (average_error_memLp ν (hf.toLp f)).ae_eq
    ((average_congr_ae ν hf.coeFn_toLp).sub hf.coeFn_toLp)

theorem average_error_tendsto_raw {ι : Type*} {l : Filter ι} (ν : ι → Measure (Space d))
    [∀ i, IsProbabilityMeasure (ν i)]
    (hs : ∀ δ : ℝ, 0 < δ → ∀ᶠ i in l, ∀ᵐ h ∂ν i, ‖h‖ ≤ δ)
    {f : Space d → E} (hf : MemLp f 2 volume) :
    Tendsto (fun i => ∫ x, ‖average (ν i) f x - f x‖ ^ 2) l (𝓝 0) := by
  apply (average_error_tendsto ν hs (hf.toLp f)).congr'
  exact Eventually.of_forall fun i => integral_congr_ae
    (((average_congr_ae (ν i) hf.coeFn_toLp).sub hf.coeFn_toLp).mono
      fun x hx => congrArg (fun y : E => ‖y‖ ^ 2) hx)

def errorL2 (ν : Measure (Space d)) [IsProbabilityMeasure ν]
    {f : Space d → E} (hf : MemLp f 2 volume) : Lp E 2 (volume : Measure (Space d)) :=
  (average_error_memLp_raw ν hf).toLp (fun x => average ν f x - f x)

theorem norm_errorL2_sq (ν : Measure (Space d)) [IsProbabilityMeasure ν]
    {f : Space d → E} (hf : MemLp f 2 volume) :
    ‖errorL2 ν hf‖ ^ 2 = ∫ x, ‖average ν f x - f x‖ ^ 2 := by
  rw [BoundedWeight.l2_norm_sq_integral]
  apply integral_congr_ae
  exact (average_error_memLp_raw ν hf).coeFn_toLp.mono
    fun x hx => congrArg (fun y : E => ‖y‖ ^ 2) hx

theorem errorL2_norm_tendsto {ι : Type*} {l : Filter ι} (ν : ι → Measure (Space d))
    [∀ i, IsProbabilityMeasure (ν i)]
    (hs : ∀ δ : ℝ, 0 < δ → ∀ᶠ i in l, ∀ᵐ h ∂ν i, ‖h‖ ≤ δ)
    {f : Space d → E} (hf : MemLp f 2 volume) :
    Tendsto (fun i => ‖errorL2 (ν i) hf‖) l (𝓝 0) := by
  have h := (average_error_tendsto_raw ν hs hf).sqrt
  have heq (i : ι) : Real.sqrt (∫ x, ‖average (ν i) f x - f x‖ ^ 2) = ‖errorL2 (ν i) hf‖ := by
    rw [← norm_errorL2_sq (ν i) hf, Real.sqrt_sq (norm_nonneg _)]
  simpa only [heq, Real.sqrt_zero] using h

end HotSpots.L2Translation
