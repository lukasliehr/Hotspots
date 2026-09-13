import HotSpots.Foundations.L2Averaging

/-! Probability averages converge in L2 when their mass outside every
neighborhood of zero tends to zero. No compact support is required. -/
noncomputable section
set_option autoImplicit false
open MeasureTheory Set Metric Filter
open scoped Topology
namespace HotSpots.L2Translation
variable {d : ℕ} {E : Type*} [NormedAddCommGroup E]
  [InnerProductSpace ℝ E] [CompleteSpace E]

theorem average_error_le_mass (ν : Measure (Space d)) [IsProbabilityMeasure ν]
    (f : Lp E 2 (volume : Measure (Space d))) {δ ε : ℝ}
    (hsmall : ∀ h, ‖h‖ ≤ δ → ‖translate f h - f‖ ≤ ε) :
    (∫ x, ‖average ν f x - f x‖ ^ 2) ≤
      ε ^ 2 + (2 * ‖f‖) ^ 2 * ν.real (closedBall (0 : Space d) δ)ᶜ := by
  let S := closedBall (0 : Space d) δ
  have hS : MeasurableSet S := isClosed_closedBall.measurableSet
  have hi := translation_square_integrable ν f
  apply (average_error_bound ν f).trans
  rw [← integral_add_compl hS hi]
  have hnear : (∫ h in S, ‖translate f h - f‖ ^ 2 ∂ν) ≤ ε ^ 2 := by
    calc
      _ ≤ ∫ _ in S, ε ^ 2 ∂ν := by
        apply setIntegral_mono_on hi.integrableOn (integrable_const _) hS
        intro h hh
        exact pow_le_pow_left₀ (norm_nonneg _) (hsmall h (by simpa [S] using hh)) 2
      _ = ν.real S * ε ^ 2 := by rw [setIntegral_const, smul_eq_mul]
      _ ≤ ε ^ 2 := by nlinarith [measureReal_le_one (μ := ν) (s := S), sq_nonneg ε]
  have hfar : (∫ h in Sᶜ, ‖translate f h - f‖ ^ 2 ∂ν) ≤
      (2 * ‖f‖) ^ 2 * ν.real Sᶜ := by
    calc
      _ ≤ ∫ _ in Sᶜ, (2 * ‖f‖) ^ 2 ∂ν := by
        apply setIntegral_mono_on hi.integrableOn (integrable_const _) hS.compl
        intro h _
        exact pow_le_pow_left₀ (norm_nonneg _) (norm_translate_sub_le f h) 2
      _ = _ := by rw [setIntegral_const, smul_eq_mul, mul_comm]
  exact add_le_add hnear hfar

theorem average_error_tendsto_of_mass {ι : Type*} {l : Filter ι}
    (ν : ι → Measure (Space d)) [∀ i, IsProbabilityMeasure (ν i)]
    (hs : ∀ δ : ℝ, 0 < δ →
      Tendsto (fun i => (ν i).real (closedBall (0 : Space d) δ)ᶜ) l (𝓝 0))
    (f : Lp E 2 (volume : Measure (Space d))) :
    Tendsto (fun i => ∫ x, ‖average (ν i) f x - f x‖ ^ 2) l (𝓝 0) := by
  apply tendsto_order.mpr
  constructor
  · intro a ha
    exact Eventually.of_forall fun _ => ha.trans_le (integral_nonneg fun _ => sq_nonneg _)
  · intro b hb
    have he : 0 < Real.sqrt b / 2 := half_pos (Real.sqrt_pos.mpr hb)
    obtain ⟨δ, hδ, hsmall⟩ := uniform_small_translations f he
    have hlim := (hs δ hδ).const_mul ((2 * ‖f‖) ^ 2)
    simp only [mul_zero] at hlim
    filter_upwards [hlim.eventually (gt_mem_nhds (half_pos hb))] with i hi
    have hh := average_error_le_mass (ν i) f (fun h hh => (hsmall h hh).le)
    apply hh.trans_lt
    nlinarith [Real.sq_sqrt hb.le]

theorem average_error_tendsto_raw_of_mass {ι : Type*} {l : Filter ι}
    (ν : ι → Measure (Space d)) [∀ i, IsProbabilityMeasure (ν i)]
    (hs : ∀ δ : ℝ, 0 < δ →
      Tendsto (fun i => (ν i).real (closedBall (0 : Space d) δ)ᶜ) l (𝓝 0))
    {f : Space d → E} (hf : MemLp f 2 volume) :
    Tendsto (fun i => ∫ x, ‖average (ν i) f x - f x‖ ^ 2) l (𝓝 0) := by
  apply (average_error_tendsto_of_mass ν hs (hf.toLp f)).congr'
  exact Eventually.of_forall fun i => integral_congr_ae
    (((average_congr_ae (ν i) hf.coeFn_toLp).sub hf.coeFn_toLp).mono
      fun x hx => congrArg (fun y : E => ‖y‖ ^ 2) hx)

end HotSpots.L2Translation
