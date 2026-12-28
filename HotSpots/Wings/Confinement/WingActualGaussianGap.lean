import HotSpots.Wings.Confinement.WingGaussianGap
import HotSpots.Wings.Geometry.WingShiftedExtension

/-! Instantiate the pure-wing gap with the constructed extension of the
actual core potential. No extension or spectral property remains assumed. -/

noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 800000
open MeasureTheory Set Filter Metric
open scoped NNReal ContDiff

namespace HotSpots.Wing

theorem actual_pureRight_gap {ψ : ℝ → ℝ} (hψ : ContDiff ℝ ∞ ψ)
    (hcompact : HasCompactSupport ψ) (β d : ℝ) {b D : ℝ} (hb : 2 ≤ b)
    {n : ℕ} (hn : 0 < n) (hD : (CoreParameter.K₁ ψ β d b) ^ 2 / 2 < D)
    (hN : 5 * CoreParameter.K₂ ψ β d b ≤ (n : ℝ)) {c m : ℝ} (hc : 0 < c) (hm : 0 < m)
    (hM : ∀ y : Space n, ‖y‖ ≤ 3 * Real.sqrt n → 4 * excessSum c y ≤ m ^ 2) :
    ∃ K : ℝ≥0, ∃ E : Space (n + 1) → ℝ, ∃ s : ℝ, ∃ hE : LipschitzWith K E,
      ConvexOn ℝ univ E ∧ (∀ z, E (Cylinder.reflection n z) = E z) ∧
      (∀ z ∈ closure (CorePotential.core n), E z = CorePotential.potential ψ β d b D z + s) ∧
      (∀ z ∈ neighborhood n m, 1 ≤ E z) ∧
      ∃ C : ℝ, 0 < C ∧ ∀ ell : ℝ, 0 < ell → ∀ a : ℝ, ∀ ha : 0 ≤ a,
        ∀ haL : a < length m, C / Real.sqrt ell ≤ a →
        ∀ u : WeightedSobolev.graph (pureRightWeight hc.le hm hM hn hE ell ha),
          Cylinder.weightedSlabTrace (n := n) (B := ball (0 : Space n) (2 * Real.sqrt n))
            (by linarith : 4 + a < 4 + length m) isOpen_ball isBounded_ball
            (convex_ball 0 _) (nonempty_ball.mpr (CoreMarginal.radius_pos hn)) false
            (pureRightWeight hc.le hm hM hn hE ell ha) u = 0 →
          ell * ‖WeightedSobolev.scalarMap (pureRightWeight hc.le hm hM hn hE ell ha) u‖ ^ 2 ≤
            WeightedSobolev.energy (pureRightWeight hc.le hm hM hn hE ell ha) u u := by
  obtain ⟨K, E, s, hE, hV, hR, hA, hP⟩ := shifted_core_extension hψ hcompact β d hb hn hD hN m
  exact ⟨K, E, s, hE, hV, hR, hA, hP, uniform_pureRight_gap hc.le hm hM hn hE hR⟩

end HotSpots.Wing
