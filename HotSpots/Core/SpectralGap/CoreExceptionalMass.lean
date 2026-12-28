import HotSpots.Core.SpectralGap.GaussianBallConditioning

/-! Exponentially small exceptional mass for the actual core cutoff under the actual ball law. -/

noncomputable section
set_option autoImplicit false
open MeasureTheory ProbabilityTheory Set Metric Filter
open scoped NNReal ENNReal Topology

namespace HotSpots.CoreMass

def ballProbability (n : ℕ) : Measure (Space n) :=
  ProbabilityTheory.cond (ProductGaussian.probability n (1 / 2))
    (ball (0 : Space n) (2 * Real.sqrt n))

def exceptionalMass (ψ : ℝ → ℝ) (β b : ℝ) (n : ℕ) : ℝ :=
  (ballProbability n).real (exceptional ψ β GaussianStatistics.baselineExcess b)

theorem exceptionalMass_nonneg (ψ : ℝ → ℝ) (β b : ℝ) (n : ℕ) :
    0 ≤ exceptionalMass ψ β b n := measureReal_nonneg

theorem exceptionalMass_eq (ψ : ℝ → ℝ) (β b : ℝ) {n : ℕ} (hn : 0 < n) :
    exceptionalMass ψ β b n =
      (GaussianBall.probability n hn (ProductGaussian.core_radius_pos hn)).real
        {y | CoreParameter.parameter ψ β GaussianStatistics.baselineExcess b y ≠ 2} := by
  unfold exceptionalMass ballProbability
  rw [ProductGaussian.conditional_half n hn (ProductGaussian.core_radius_pos hn)]
  rfl

def rate (M β : ℝ) : ℝ :=
  GaussianStatistics.concentrationRate M (deviation β GaussianStatistics.baselineExcess)

theorem rate_pos (M : ℝ) {β : ℝ} (hβ : 0 < β) : 0 < rate M β :=
  GaussianStatistics.concentrationRate_pos M (deviation_pos hβ GaussianStatistics.baselineExcess_pos)

theorem exceptionalMass_bound {ψ : ℝ → ℝ} (hψ : Measurable ψ) {M : ℝ}
    (hM : ∀ r, |ψ r| ≤ M) {β : ℝ} (hβ : 0 < β)
    (hf : (∫ r, ψ r ∂gaussianReal 0 (1 / 2)) ≤ -β) (b : ℝ) {n : ℕ} (hn : 0 < n) :
    exceptionalMass ψ β b n ≤ (48 / 7 : ℝ) * Real.exp (-rate M β * n) := by
  have h := conditional_event_bound measurableSet_ball (ProductGaussian.core_ball_mass hn)
    (exceptional ψ β GaussianStatistics.baselineExcess b)
  have he := exceptional_probability hn hψ hM (ProductGaussian.independent n (1 / 2))
    (ProductGaussian.coordinate_law n (1 / 2)) hβ hf b
  change exceptionalMass ψ β b n ≤ _ at h
  have hmul := mul_le_mul_of_nonneg_left he (by norm_num : (0 : ℝ) ≤ 8 / 7)
  unfold rate
  linarith

theorem exponential_tendsto (C : ℝ) {c : ℝ} (hc : 0 < c) :
    Tendsto (fun n : ℕ => C * Real.exp (-c * n)) atTop (𝓝 0) := by
  have hn : Tendsto (fun n : ℕ => (n : ℝ)) atTop atTop := tendsto_natCast_atTop_atTop
  have he := Real.tendsto_exp_neg_atTop_nhds_zero.comp (hn.const_mul_atTop hc)
  simpa only [Function.comp_def, neg_mul, mul_zero] using he.const_mul C

theorem exceptionalMass_tendsto {ψ : ℝ → ℝ} (hψ : Measurable ψ) {M : ℝ}
    (hM : ∀ r, |ψ r| ≤ M) {β : ℝ} (hβ : 0 < β)
    (hf : (∫ r, ψ r ∂gaussianReal 0 (1 / 2)) ≤ -β) (b : ℝ) :
    Tendsto (exceptionalMass ψ β b) atTop (𝓝 0) := by
  apply squeeze_zero' (Filter.Eventually.of_forall (exceptionalMass_nonneg ψ β b)) _
    (exponential_tendsto (48 / 7) (rate_pos M hβ))
  filter_upwards [eventually_gt_atTop (0 : ℕ)] with n hn
  exact exceptionalMass_bound hψ hM hβ hf b hn

theorem exceptionalMass_eventually_lt_one {ψ : ℝ → ℝ} (hψ : Measurable ψ) {M : ℝ}
    (hM : ∀ r, |ψ r| ≤ M) {β : ℝ} (hβ : 0 < β)
    (hf : (∫ r, ψ r ∂gaussianReal 0 (1 / 2)) ≤ -β) (b : ℝ) :
    ∀ᶠ n : ℕ in atTop, exceptionalMass ψ β b n < 1 :=
  (exceptionalMass_tendsto hψ hM hβ hf b).eventually (eventually_lt_nhds (by norm_num : (0 : ℝ) < 1))

theorem exists_constants {ψ : ℝ → ℝ} (hψ : Continuous ψ) (hc : HasCompactSupport ψ)
    {β : ℝ} (hβ : 0 < β) (hf : (∫ r, ψ r ∂gaussianReal 0 (1 / 2)) ≤ -β) (b : ℝ) :
    ∃ C c : ℝ, 0 < C ∧ 0 < c ∧
      (∀ n : ℕ, 0 < n → exceptionalMass ψ β b n ≤ C * Real.exp (-c * n)) ∧
      Tendsto (exceptionalMass ψ β b) atTop (𝓝 0) ∧
      (∀ᶠ n : ℕ in atTop, exceptionalMass ψ β b n < 1) := by
  obtain ⟨M, hM⟩ := hc.exists_bound_of_continuous hψ
  have hM' : ∀ r, |ψ r| ≤ M := by simpa only [Real.norm_eq_abs] using hM
  exact ⟨48 / 7, rate M β, by norm_num, rate_pos M hβ,
    fun _ hn => exceptionalMass_bound hψ.measurable hM' hβ hf b hn,
    exceptionalMass_tendsto hψ.measurable hM' hβ hf b,
    exceptionalMass_eventually_lt_one hψ.measurable hM' hβ hf b⟩

/-- The fixed, explicitly constructed detector and its Gaussian margin satisfy the full
exceptional-mass conclusion; `exceptionalMass_eq` identifies the original normalized ball law. -/
theorem actual_detector_mass (astar : ℝ) {δ : ℝ} (hδ : 0 < δ) (b : ℝ) :
    ∃ C c : ℝ, 0 < C ∧ 0 < c ∧
      (∀ n : ℕ, 0 < n →
        exceptionalMass (Detector.testFunction astar δ hδ) (Detector.gaussianMargin (Detector.width astar δ)) b n ≤
          C * Real.exp (-c * n)) ∧
      Tendsto (exceptionalMass (Detector.testFunction astar δ hδ)
        (Detector.gaussianMargin (Detector.width astar δ)) b) atTop (𝓝 0) ∧
      (∀ᶠ n : ℕ in atTop, exceptionalMass (Detector.testFunction astar δ hδ)
        (Detector.gaussianMargin (Detector.width astar δ)) b n < 1) := by
  have hf := Detector.testFunction_properties astar hδ
  exact exists_constants hf.2.1.continuous hf.2.2.1
    (Detector.gaussianMargin_pos (Detector.width_conditions astar hδ).1)
    (Detector.testFunction_gaussian astar hδ (by norm_num : (1 / 2 : ℝ≥0) ∈ Icc (1 / 2) 1)) b

end HotSpots.CoreMass
