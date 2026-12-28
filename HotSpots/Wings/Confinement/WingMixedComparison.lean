import HotSpots.Wings.Confinement.SlabMixedComparison
import HotSpots.Wings.Confinement.WingActualGaussianGap

/-! Mixed comparison for the actual pure wing, including the constructed
extension of the core potential and a threshold fixed before ell varies. -/

noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 800000
open MeasureTheory Set Filter Metric
open scoped NNReal ContDiff

namespace HotSpots.Wing

open Cylinder WeightedSobolev

variable {n : ℕ} {c m : ℝ} (hc : 0 ≤ c) (hm : 0 < m)
  (hM : ∀ y : Space n, ‖y‖ ≤ 3 * Real.sqrt n → 4 * excessSum c y ≤ m ^ 2)
  (hn : 0 < n) {E : Space (n + 1) → ℝ} {K : ℝ≥0} (hE : LipschitzWith K E)

theorem pureRight_comparison {ell a lam : ℝ} (hell : 0 < ell) (ha : 0 ≤ a)
    (haL : a < length m) (hlam : lam < ell)
    (hPure : ∀ z ∈ Icc a (length m), ∀ y ∈ closedBall (0 : Space n) (2 * Real.sqrt n),
      potential E c m ell (point n (4 + z, y)) = ell * z ^ 2 / (2 * radial c m y))
    (u : graph (pureRightWeight hc hm hM hn hE ell ha))
    (htrace : ∀ᵐ y ∂volume.restrict (ball (0 : Space n) (2 * Real.sqrt n)),
      0 ≤ weightedSlabTrace (by linarith : 4 + a < 4 + length m) isOpen_ball
        isBounded_ball (convex_ball 0 _) (nonempty_ball.mpr (CoreMarginal.radius_pos hn)) false
        (pureRightWeight hc hm hM hn hE ell ha) u y)
    (hweak : ∀ v : graph (pureRightWeight hc hm hM hn hE ell ha),
      (∀ᵐ z ∂(pureRightWeight hc hm hM hn hE ell ha).measure,
        0 ≤ scalarMap (pureRightWeight hc hm hM hn hE ell ha) v z) →
      weightedSlabTrace (by linarith : 4 + a < 4 + length m) isOpen_ball isBounded_ball
        (convex_ball 0 _) (nonempty_ball.mpr (CoreMarginal.radius_pos hn)) false
        (pureRightWeight hc hm hM hn hE ell ha) v = 0 →
      0 ≤ energy (pureRightWeight hc hm hM hn hE ell ha) u v -
        lam * inner ℝ (scalarMap (pureRightWeight hc hm hM hn hE ell ha) u)
          (scalarMap (pureRightWeight hc hm hM hn hE ell ha) v)) :
    ∀ᵐ z ∂volume.restrict (pureRightDomain n m a),
      0 ≤ scalarMap (pureRightWeight hc hm hM hn hE ell ha) u z :=
  slab_mixed_comparison (by linarith : 4 + a < 4 + length m) isOpen_ball isBounded_ball
    (convex_ball 0 _) (nonempty_ball.mpr (CoreMarginal.radius_pos hn))
    (pureRightWeight hc hm hM hn hE ell ha) hlam
    (pureRight_gap hc hm hM hn hE hell ha haL hPure) u htrace hweak

theorem uniform_pureRight_comparison (he : ∀ z, E (reflection n z) = E z) :
    ∃ C : ℝ, 0 < C ∧ ∀ ell : ℝ, 0 < ell → ∀ a : ℝ, ∀ ha : 0 ≤ a,
      ∀ haL : a < length m, C / Real.sqrt ell ≤ a → ∀ lam : ℝ, lam < ell →
      ∀ u : graph (pureRightWeight hc hm hM hn hE ell ha),
        (∀ᵐ y ∂volume.restrict (ball (0 : Space n) (2 * Real.sqrt n)),
          0 ≤ weightedSlabTrace (by linarith : 4 + a < 4 + length m) isOpen_ball isBounded_ball
            (convex_ball 0 _) (nonempty_ball.mpr (CoreMarginal.radius_pos hn)) false
            (pureRightWeight hc hm hM hn hE ell ha) u y) →
        (∀ v : graph (pureRightWeight hc hm hM hn hE ell ha),
          (∀ᵐ z ∂(pureRightWeight hc hm hM hn hE ell ha).measure,
            0 ≤ scalarMap (pureRightWeight hc hm hM hn hE ell ha) v z) →
          weightedSlabTrace (by linarith : 4 + a < 4 + length m) isOpen_ball isBounded_ball
            (convex_ball 0 _) (nonempty_ball.mpr (CoreMarginal.radius_pos hn)) false
            (pureRightWeight hc hm hM hn hE ell ha) v = 0 →
          0 ≤ energy (pureRightWeight hc hm hM hn hE ell ha) u v -
            lam * inner ℝ (scalarMap (pureRightWeight hc hm hM hn hE ell ha) u)
              (scalarMap (pureRightWeight hc hm hM hn hE ell ha) v)) →
        ∀ᵐ z ∂volume.restrict (pureRightDomain n m a),
          0 ≤ scalarMap (pureRightWeight hc hm hM hn hE ell ha) u z := by
  obtain ⟨C, hC, hPure⟩ := potential_pure_threshold hc hm hM hE.continuous he
  refine ⟨C, hC, ?_⟩
  intro ell hell a ha haL hCa lam hlam u ht hw
  apply pureRight_comparison hc hm hM hn hE hell ha haL hlam _ u ht hw
  intro z hz y hy
  exact (hPure ell hell z ⟨hCa.trans hz.1, hz.2⟩ y hy).1

theorem actual_pureRight_comparison {ψ : ℝ → ℝ} (hψ : ContDiff ℝ ∞ ψ)
    (hcompact : HasCompactSupport ψ) (β d : ℝ) {b D : ℝ} (hb : 2 ≤ b)
    {n : ℕ} (hn : 0 < n) (hD : (CoreParameter.K₁ ψ β d b) ^ 2 / 2 < D)
    (hN : 5 * CoreParameter.K₂ ψ β d b ≤ (n : ℝ)) {c m : ℝ} (hc : 0 < c) (hm : 0 < m)
    (hM : ∀ y : Space n, ‖y‖ ≤ 3 * Real.sqrt n → 4 * excessSum c y ≤ m ^ 2) :
    ∃ K : ℝ≥0, ∃ E : Space (n + 1) → ℝ, ∃ s : ℝ, ∃ hE : LipschitzWith K E,
      ConvexOn ℝ univ E ∧ (∀ z, E (reflection n z) = E z) ∧
      (∀ z ∈ closure (CorePotential.core n), E z = CorePotential.potential ψ β d b D z + s) ∧
      (∀ z ∈ neighborhood n m, 1 ≤ E z) ∧
    ∃ C : ℝ, 0 < C ∧ ∀ ell : ℝ, 0 < ell → ∀ a : ℝ, ∀ ha : 0 ≤ a,
      ∀ haL : a < length m, C / Real.sqrt ell ≤ a → ∀ lam : ℝ, lam < ell →
      ∀ u : graph (pureRightWeight hc.le hm hM hn hE ell ha),
        (∀ᵐ y ∂volume.restrict (ball (0 : Space n) (2 * Real.sqrt n)),
          0 ≤ weightedSlabTrace (by linarith : 4 + a < 4 + length m) isOpen_ball isBounded_ball
            (convex_ball 0 _) (nonempty_ball.mpr (CoreMarginal.radius_pos hn)) false
            (pureRightWeight hc.le hm hM hn hE ell ha) u y) →
        (∀ v : graph (pureRightWeight hc.le hm hM hn hE ell ha),
          (∀ᵐ z ∂(pureRightWeight hc.le hm hM hn hE ell ha).measure,
            0 ≤ scalarMap (pureRightWeight hc.le hm hM hn hE ell ha) v z) →
          weightedSlabTrace (by linarith : 4 + a < 4 + length m) isOpen_ball isBounded_ball
            (convex_ball 0 _) (nonempty_ball.mpr (CoreMarginal.radius_pos hn)) false
            (pureRightWeight hc.le hm hM hn hE ell ha) v = 0 →
          0 ≤ energy (pureRightWeight hc.le hm hM hn hE ell ha) u v -
            lam * inner ℝ (scalarMap (pureRightWeight hc.le hm hM hn hE ell ha) u)
              (scalarMap (pureRightWeight hc.le hm hM hn hE ell ha) v)) →
        ∀ᵐ z ∂volume.restrict (pureRightDomain n m a),
          0 ≤ scalarMap (pureRightWeight hc.le hm hM hn hE ell ha) u z := by
  obtain ⟨K, E, s, hE, hV, hR, hA, hP⟩ := shifted_core_extension hψ hcompact β d hb hn hD hN m
  exact ⟨K, E, s, hE, hV, hR, hA, hP, uniform_pureRight_comparison hc.le hm hM hn hE hR⟩

end HotSpots.Wing
