import HotSpots.Wings.Geometry.WingShiftedExtension

/-! The full wing geometry conclusion for the actual extended core potential. -/

noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 800000
open Set Metric
open scoped ContDiff NNReal

namespace HotSpots.Wing

variable {ψ : ℝ → ℝ} (hψ : ContDiff ℝ ∞ ψ) (hcompact : HasCompactSupport ψ)
  (β d : ℝ) {b D : ℝ} (hb : 2 ≤ b)

include hψ hcompact hb in
theorem actual_geometry {n : ℕ} (hn : 0 < n)
    (hD : (CoreParameter.K₁ ψ β d b) ^ 2 / 2 < D)
    (hN : 5 * CoreParameter.K₂ ψ β d b ≤ (n : ℝ)) {c m : ℝ} (hc : 0 < c) (hm : 0 < m)
    (hM : ∀ y : Space n, ‖y‖ ≤ 3 * Real.sqrt n → 4 * excessSum c y ≤ m ^ 2) :
    ∃ K : ℝ≥0, ∃ E : Space (n + 1) → ℝ, ∃ s C : ℝ,
      0 < C ∧ LipschitzWith K E ∧ ConvexOn ℝ univ E ∧
      (∀ z, E (Cylinder.reflection n z) = E z) ∧
      (∀ z ∈ closure (CorePotential.core n), E z = CorePotential.potential ψ β d b D z + s) ∧
      (∀ z ∈ neighborhood n m, 1 ≤ E z) ∧
      IsOpen (neighborhood n m) ∧ Convex ℝ (neighborhood n m) ∧
      closure (domain n m) ⊆ neighborhood n m ∧
      ∀ ell : ℝ, 0 < ell →
        ConvexOn ℝ (neighborhood n m) (potential E c m ell) ∧
        (∃ J : ℝ≥0, LipschitzOnWith J (potential E c m ell) (neighborhood n m)) ∧
        (∀ z, potential E c m ell (Cylinder.reflection n z) = potential E c m ell z) ∧
        (∀ z ∈ closure (CorePotential.core n), potential E c m ell z = CorePotential.potential ψ β d b D z + s) ∧
        (∀ z ∈ Icc (C / Real.sqrt ell) (length m), ∀ y ∈ closedBall (0 : Space n) (2 * Real.sqrt n),
          potential E c m ell (Cylinder.point n (4 + z, y)) = ell * z ^ 2 / (2 * radial c m y) ∧
          potential E c m ell (Cylinder.point n (-4 - z, y)) = ell * z ^ 2 / (2 * radial c m y)) ∧
        ∀ y ∈ closedBall (0 : Space n) (2 * Real.sqrt n),
          MonotoneOn (fun z => potential E c m ell (Cylinder.point n (4 + z, y))) (Icc 0 (length m)) ∧
          ∀ z ∈ Icc (0 : ℝ) (length m), ell * z ^ 2 / 2 ≤ potential E c m ell (Cylinder.point n (4 + z, y)) := by
  obtain ⟨K, E, s, hL, hV, hR, hA, hP⟩ := shifted_core_extension hψ hcompact β d hb hn hD hN m
  obtain ⟨C, hC, hPure⟩ := potential_pure_threshold hc.le hm hM hL.continuous hR
  refine ⟨K, E, s, C, hC, hL, hV, hR, hA, hP, neighborhood_open n m, neighborhood_convex n m,
    closure_domain_subset_neighborhood hn m, ?_⟩
  intro ell hell
  refine ⟨potential_convex hc.le hm hM hV hell.le, potential_lipschitzOn hc.le hm hM hL ell,
    potential_even hR c m ell, ?_, hPure ell hell, ?_⟩
  · intro z hz
    exact (potential_core c m ell hz ((by norm_num : (0 : ℝ) ≤ 1).trans
      (hP z (core_subset_wing_neighborhood hn hm hz)))).trans (hA z hz)
  · intro y hy
    have h := potential_fiber_bounds hc.le hm hM hV hR hell.le hy
    refine ⟨?_, fun z hz => h.2 z hz.1⟩
    intro z hz w hw hzw
    exact h.1 hz.1 hw.1 hzw

end HotSpots.Wing
