import HotSpots.Wings.Confinement.WingMassAsymptotics

/-! The complete Gaussian wing mass conclusion for the actual constructed extension and weights. -/

noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 800000
open MeasureTheory Set Filter Metric
open scoped NNReal ContDiff Topology

namespace HotSpots.Wing

theorem weight_mass {n : ℕ} {c m : ℝ} (hc : 0 ≤ c) (hm : 0 < m)
    (hM : ∀ y : Space n, ‖y‖ ≤ 3 * Real.sqrt n → 4 * excessSum c y ≤ m ^ 2)
    (hn : 0 < n) {E : Space (n + 1) → ℝ} {K : ℝ≥0} (hE : LipschitzWith K E) (ell : ℝ) :
    (weight hc hm hM hn hE ell).measure.real univ = normalization E c m ell := by
  have h := (weight hc hm hM hn hE ell).integral_real_density (weight_density hc hm hM hn hE ell)
    (fun _ => (1 : ℝ))
  simpa only [integral_const, smul_eq_mul, mul_one, normalization] using h

variable {ψ : ℝ → ℝ} (hψ : ContDiff ℝ ∞ ψ) (hcompact : HasCompactSupport ψ)
  (β d : ℝ) {b D : ℝ} (hb : 2 ≤ b)

include hψ hcompact hb in
theorem actual_mass {n : ℕ} (hn : 0 < n)
    (hD : (CoreParameter.K₁ ψ β d b) ^ 2 / 2 < D)
    (hN : 5 * CoreParameter.K₂ ψ β d b ≤ (n : ℝ)) {c m : ℝ} (hc : 0 < c) (hm : 0 < m)
    (hM : ∀ y : Space n, ‖y‖ ≤ 3 * Real.sqrt n → 4 * excessSum c y ≤ m ^ 2) :
    ∃ K : ℝ≥0, ∃ E : Space (n + 1) → ℝ, ∃ s : ℝ,
      LipschitzWith K E ∧ ConvexOn ℝ univ E ∧
      (∀ z, E (Cylinder.reflection n z) = E z) ∧
      (∀ z ∈ closure (CorePotential.core n), E z = CorePotential.potential ψ β d b D z + s) ∧
      (∀ z ∈ neighborhood n m, 1 ≤ E z) ∧
      0 < coreNormalization E ∧
      (∀ ell : ℝ, 0 < ell → 0 < normalization E c m ell ∧
        0 ≤ normalization E c m ell - coreNormalization E ∧
        normalization E c m ell - coreNormalization E ≤
          6 * volume.real (ball (0 : Space n) (2 * Real.sqrt n)) / Real.sqrt ell) ∧
      Tendsto (normalization E c m) atTop (𝓝 (coreNormalization E)) := by
  obtain ⟨K, E, s, hL, hV, hR, hA, hP⟩ := shifted_core_extension hψ hcompact β d hb hn hD hN m
  have hcore : ∀ z ∈ CorePotential.core n, 0 ≤ E z := by
    intro z hz
    exact (by norm_num : (0 : ℝ) ≤ 1).trans
      (hP z (core_subset_wing_neighborhood hn hm (subset_closure hz)))
  refine ⟨K, E, s, hL, hV, hR, hA, hP, coreNormalization_pos hn hL.continuous, ?_,
    normalization_tendsto hc.le hm hM hn hL hR hcore⟩
  intro ell hell
  exact ⟨normalization_pos hc.le hm hM hn hL ell, normalization_error hc.le hm hM hn hL hR hcore hell⟩

end HotSpots.Wing
