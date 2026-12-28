import HotSpots.Wings.Confinement.WingBarrier
import HotSpots.Wings.Geometry.WingShiftedExtension

/-! Instantiate both weak wing barriers with the actual constructed core extension. -/

noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 800000
open MeasureTheory Set Filter Metric
open scoped NNReal ContDiff

namespace HotSpots.Wing
open Cylinder WeightedSobolev

theorem actual_wing_barrier {ψ : ℝ → ℝ} (hψ : ContDiff ℝ ∞ ψ)
    (hcompact : HasCompactSupport ψ) (β d : ℝ) {b D : ℝ} (hb : 2 ≤ b)
    {n : ℕ} (hn : 0 < n) (hD : (CoreParameter.K₁ ψ β d b) ^ 2 / 2 < D)
    (hN : 5 * CoreParameter.K₂ ψ β d b ≤ (n : ℝ)) {c m : ℝ} (hc : 0 < c) (hm : 0 < m)
    (hM : ∀ y : Space n, ‖y‖ ≤ 3 * Real.sqrt n → 4 * excessSum c y ≤ m ^ 2) :
    ∃ K : ℝ≥0, ∃ E : Space (n + 1) → ℝ, ∃ s : ℝ, ∃ hE : LipschitzWith K E,
      ∃ he : ∀ z, E (reflection n z) = E z,
      ConvexOn ℝ univ E ∧
      (∀ z ∈ closure (CorePotential.core n), E z = CorePotential.potential ψ β d b D z + s) ∧
      (∀ z ∈ neighborhood n m, 1 ≤ E z) ∧
    ∃ C : ℝ, 0 < C ∧ ∀ (ell a lam L beta H : ℝ), 0 < ell → ∀ ha : 0 ≤ a,
      ∀ haL : a < length m, 0 ≤ L → L < ell → 0 < beta →
      2 * (L + 1) ≤ beta * C → beta * length m / Real.sqrt ell ≤ 1 →
      C / Real.sqrt ell ≤ a → 0 ≤ lam → lam ≤ L → 0 ≤ H →
      ∀ F : graph (weight hc.le hm hM hn hE ell), IsFormEigenfunction (weight hc.le hm hM hn hE ell) lam F →
      (∀ᵐ y ∂volume.restrict (ball (0 : Space n) (2 * Real.sqrt n)),
        |rightEntranceTrace hc.le hm hM hn hE ell ha haL F y| ≤ H) →
      (∀ᵐ y ∂volume.restrict (ball (0 : Space n) (2 * Real.sqrt n)),
        |rightEntranceTrace hc.le hm hM hn hE ell ha haL (reflectGraph hc.le hm hM hn hE he ell F) y| ≤ H) →
      (∀ᵐ z ∂volume.restrict (pureRightDomain n m a),
        |scalarMap (weight hc.le hm hM hn hE ell) F z| ≤ H * affineAxial n 4 (beta / Real.sqrt ell) z) ∧
      (∀ᵐ z ∂volume.restrict (pureLeftDomain n m a),
        |scalarMap (weight hc.le hm hM hn hE ell) F z| ≤ H * affineAxial n 4 (beta / Real.sqrt ell) (reflection n z)) ∧
      (∀ f : Space (n + 1) → ℝ, ContinuousOn f (closure (Wing.domain n m)) →
        scalarMap (weight hc.le hm hM hn hE ell) F =ᵐ[(weight hc.le hm hM hn hE ell).measure] f →
        (∀ z ∈ closure (pureRightDomain n m a), |f z| ≤ H * affineAxial n 4 (beta / Real.sqrt ell) z) ∧
        (∀ z ∈ closure (pureLeftDomain n m a), |f z| ≤ H * affineAxial n 4 (beta / Real.sqrt ell) (reflection n z))) := by
  obtain ⟨K, E, s, hE, hV, hR, hA, hP⟩ := shifted_core_extension hψ hcompact β d hb hn hD hN m
  exact ⟨K, E, s, hE, hR, hV, hA, hP, uniform_wing_barrier hc.le hm hM hn hE hR⟩

end HotSpots.Wing
