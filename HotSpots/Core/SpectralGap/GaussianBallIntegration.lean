import HotSpots.Core.SpectralGap.GaussianBallPolar

/-! Exact volume and polar integral formulas, and bounded continuous data on the ball. -/

noncomputable section
set_option autoImplicit false
open MeasureTheory Set Filter Metric
open scoped ENNReal NNReal

namespace HotSpots.GaussianBall

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

theorem weight_real_density (n : ℕ) (hn : 0 < n) {R : ℝ} (hR : 0 < R) (x : Space n) :
    ((weight n hn hR).density x : ℝ) = normalizedDensity n R x :=
  Real.coe_toNNReal _ (mul_pos (inv_pos.mpr (normalization_pos hn hR)) (density_pos n x)).le

theorem probability_integral (n : ℕ) (hn : 0 < n) {R : ℝ} (hR : 0 < R) (F : Space n → E) :
    (∫ x, F x ∂probability n hn hR) =
      (normalization n R)⁻¹ • ∫ x in ball (0 : Space n) R, density n x • F x := by
  rw [probability, BoundedWeight.integral_density, ← integral_smul]
  apply integral_congr_ae
  exact Eventually.of_forall fun x => by
    change ((weight n hn hR).density x : ℝ) • F x = (normalization n R)⁻¹ • (density n x • F x)
    rw [weight_real_density]
    exact mul_smul _ _ _

theorem normalization_eq_integral (n : ℕ) (hn : 0 < n) {R : ℝ} (hR : 0 < R) :
    normalization n R = ∫ x in ball (0 : Space n) R, density n x := by
  have hh := probability_integral n hn hR (fun _ => (1 : ℝ))
  have he : 1 = (normalization n R)⁻¹ * ∫ x in ball (0 : Space n) R, density n x := by
    simpa only [integral_const, measureReal_def, measure_univ, ENNReal.toReal_one, smul_eq_mul, one_mul, mul_one] using hh
  calc
    _ = normalization n R * 1 := by ring
    _ = normalization n R * ((normalization n R)⁻¹ * ∫ x in ball (0 : Space n) R, density n x) := by rw [← he]
    _ = _ := by rw [← mul_assoc, mul_inv_cancel₀ (normalization_pos hn hR).ne', one_mul]

theorem probability_integral_product (n : ℕ) (hn : 0 < n) {R : ℝ} (hR : 0 < R)
    {F : Space n → E} (hF : AEStronglyMeasurable F (probability n hn hR)) :
    (∫ x, F x ∂probability n hn hR) =
      ∫ z, F (point n z) ∂(Polar.sphereProbability n).prod (RadialGaussian.probability n hR) := by
  have hm : AEStronglyMeasurable F
      (((Polar.sphereProbability n).prod (RadialGaussian.probability n hR)).map (point n)) := by
    rwa [point_map n hn hR]
  have hh := integral_map (point_continuous n).aemeasurable hm
  rwa [point_map n hn hR] at hh

theorem probability_integral_polar (n : ℕ) (hn : 0 < n) {R : ℝ} (hR : 0 < R)
    {F : Space n → E} (hF : Integrable F (probability n hn hR)) :
    (∫ x, F x ∂probability n hn hR) =
      ∫ u : Polar.UnitSphere n, ∫ r, F (r • (u : Space n)) ∂ RadialGaussian.probability n hR
        ∂Polar.sphereProbability n := by
  rw [probability_integral_product n hn hR hF.aestronglyMeasurable]
  exact integral_prod _ ((point_measurePreserving n hn hR).integrable_comp_of_integrable hF)

omit [NormedSpace ℝ E] in
theorem continuousOn_memLp (n : ℕ) (hn : 0 < n) {R : ℝ} (hR : 0 < R)
    {F : Space n → E} (hF : ContinuousOn F (closedBall (0 : Space n) R)) (p : ℝ≥0∞) :
    MemLp F p (probability n hn hR) := by
  have hm : AEStronglyMeasurable F (probability n hn hR) :=
    ((hF.mono ball_subset_closedBall).aestronglyMeasurable measurableSet_ball).mono_ac
      (probability_absolutelyContinuous n hn hR)
  obtain ⟨M, hM⟩ := (isCompact_closedBall (0 : Space n) R).exists_bound_of_continuousOn hF
  exact MemLp.of_bound hm M ((ae_mem_ball n hn hR).mono fun x hx => hM x (ball_subset_closedBall hx))

end HotSpots.GaussianBall

namespace HotSpots.RadialGaussian

theorem ae_mem_interval (n : ℕ) {R : ℝ} (hR : 0 < R) :
    ∀ᵐ r ∂probability n hR, r ∈ Ioo 0 R :=
  (ae_restrict_mem measurableSet_Ioo).filter_mono (withDensity_absolutelyContinuous _ _).ae_le

theorem continuousOn_memLp {E : Type*} [NormedAddCommGroup E] (n : ℕ) {R : ℝ} (hR : 0 < R)
    {F : ℝ → E} (hF : ContinuousOn F (Icc 0 R)) (p : ℝ≥0∞) : MemLp F p (probability n hR) := by
  have hm : AEStronglyMeasurable F (probability n hR) :=
    ((hF.mono Ioo_subset_Icc_self).aestronglyMeasurable measurableSet_Ioo).mono_ac
      (withDensity_absolutelyContinuous _ _)
  obtain ⟨M, hM⟩ := isCompact_Icc.exists_bound_of_continuousOn hF
  exact MemLp.of_bound hm M ((ae_mem_interval n hR).mono fun r hr => hM r (Ioo_subset_Icc_self hr))

end HotSpots.RadialGaussian
