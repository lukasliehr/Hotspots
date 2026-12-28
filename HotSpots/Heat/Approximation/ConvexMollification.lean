import HotSpots.Sobolev.Approximation.LipschitzMollification

/-! Probability convolution preserves convexity and the exact global Lipschitz bound. -/

noncomputable section
set_option autoImplicit false
open MeasureTheory Set Metric Filter
open scoped Topology ContDiff NNReal

namespace HotSpots.LipschitzAnalysis

variable {d : ℕ} {f : Space d → ℝ} {L : ℝ≥0}

theorem regularize_average (k : Mollification.ProbabilityKernel d) (f : Space d → ℝ)
    (x : Space d) : regularize k f x = ∫ h, f (x - h) ∂k.measure := by
  rw [k.integral_measure, regularize_integral]
  rfl

theorem probability_translate_integrable (k : Mollification.ProbabilityKernel d)
    (hf : LipschitzWith L f) {r : ℝ} (hs : tsupport k ⊆ closedBall (0 : Space d) r)
    (x : Space d) : Integrable (fun h => f (x - h)) k.measure := by
  apply Integrable.of_bound (hf.continuous.comp (continuous_const.sub continuous_id)).aestronglyMeasurable
    (‖f x‖ + (L : ℝ) * r)
  filter_upwards [k.ae_norm_le hs] with h hh
  have hd : ‖f (x - h) - f x‖ ≤ (L : ℝ) * ‖h‖ := by
    simpa only [sub_sub_cancel_left, norm_neg] using hf.norm_sub_le (x - h) x
  exact (norm_le_norm_sub_add (f (x - h)) (f x)).trans
    (by linarith [mul_le_mul_of_nonneg_left hh L.coe_nonneg])

theorem regularize_lipschitz (k : Mollification.ProbabilityKernel d)
    (hf : LipschitzWith L f) {r : ℝ} (hs : tsupport k ⊆ closedBall (0 : Space d) r) :
    LipschitzWith L (regularize k f) := by
  apply LipschitzWith.of_dist_le_mul
  intro x y
  rw [dist_eq_norm, dist_eq_norm, regularize_average, regularize_average,
    ← integral_sub (probability_translate_integrable k hf hs x) (probability_translate_integrable k hf hs y)]
  have hb : ∀ᵐ h ∂k.measure, ‖f (x - h) - f (y - h)‖ ≤ (L : ℝ) * ‖x - y‖ :=
    Eventually.of_forall fun h => by
      simpa only [sub_sub_sub_cancel_right] using hf.norm_sub_le (x - h) (y - h)
  have h := norm_integral_le_of_norm_le_const (μ := k.measure) hb
  simpa using h

theorem regularize_convex (k : Mollification.ProbabilityKernel d)
    (hf : LipschitzWith L f) (hc : ConvexOn ℝ univ f)
    {r : ℝ} (hs : tsupport k ⊆ closedBall (0 : Space d) r) :
    ConvexOn ℝ univ (regularize k f) := by
  refine ⟨convex_univ, ?_⟩
  intro x _ y _ s t hsp htp hst
  simp only [smul_eq_mul]
  rw [regularize_average, regularize_average, regularize_average]
  have hi (z : Space d) := probability_translate_integrable k hf hs z
  calc
    (∫ h, f (s • x + t • y - h) ∂k.measure) ≤
        ∫ h, s * f (x - h) + t * f (y - h) ∂k.measure := by
      apply integral_mono_ae (hi _) (((hi x).const_mul s).add ((hi y).const_mul t))
      apply Eventually.of_forall
      intro h
      have he : s • (x - h) + t • (y - h) = s • x + t • y - h := by
        calc
          _ = s • x + t • y - (s + t) • h := by module
          _ = _ := by rw [hst, one_smul]
      simpa only [he, smul_eq_mul, Pi.add_apply] using hc.2 (mem_univ (x - h)) (mem_univ (y - h)) hsp htp hst
    _ = _ := by
      rw [integral_add ((hi x).const_mul s) ((hi y).const_mul t), integral_const_mul, integral_const_mul]

end HotSpots.LipschitzAnalysis
