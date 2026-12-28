import HotSpots.Heat.Comparison.ActualLevelHeatMonotonicity
import HotSpots.Heat.Comparison.BallHeatRadial

/-! The constructed heat preserves radial monotonicity on the ball. The
norm-square boundary value is therefore at least its invariant volume mean. -/

noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 1600000
open MeasureTheory Set Metric
open scoped Topology ContDiff NNReal

namespace HotSpots.WeightedSobolev
open ClassicalPDE

theorem actual_neumann_level_monotone_of_domain_eq
    {n : ℕ} {D : Set (Space (n + 1))} {q : Space (n + 1) → ℝ} {c r : ℝ} {a : Space (n + 1)}
    (hD : D = {x | q x < c})
    (hq : ContDiff ℝ ∞ q) (hqc : ConvexOn ℝ univ q)
    (ho : IsOpen D) (hb : Bornology.IsBounded D) (hc : Convex ℝ D) (hn : D.Nonempty)
    (hg : ∀ x, q x = c → gradient q x ≠ 0)
    (hr : 0 < r) (hinner : ball a r ⊆ D)
    (W : Weight D)
    (hw : ∀ᵐ x ∂volume.restrict D, (W.density x : ℝ) = Real.exp (-(0 : ℝ)))
    {LU : ℝ≥0} (hUL : LipschitzOnWith LU (fun _ : Space (n + 1) => (0 : ℝ)) D)
    (hUc : ConvexOn ℝ D (fun _ : Space (n + 1) => (0 : ℝ)))
    [CompactSpace (closure D)] [IsFiniteMeasure (volume.restrict D)]
    (f : C(closure D, ℝ))
    (hf : ∀ x y : closure D, q x ≤ q y → f x ≤ f y)
    (hlevel : ∀ t : ℝ≥0, ∀ x y : closure D, q x = q y →
      continuousNeumannHeat W (Nat.succ_pos n) ho hb hc hn hUL hUc hw t f x =
      continuousNeumannHeat W (Nat.succ_pos n) ho hb hc hn hUL hUc hw t f y)
    (t : ℝ≥0) :
    ∀ x y : closure D, q x ≤ q y →
      continuousNeumannHeat W (Nat.succ_pos n) ho hb hc hn hUL hUc hw t f x ≤
      continuousNeumannHeat W (Nat.succ_pos n) ho hb hc hn hUL hUc hw t f y := by
  subst D
  exact actual_neumann_level_monotone hq hqc hb hn hg hr hinner W hw hUL hUc f hf hlevel t

end HotSpots.WeightedSobolev

namespace HotSpots.OrdinaryBallHeat
open WeightedSobolev
variable {n : ℕ} {R : ℝ}
section FixedRadius
variable [CompactSpace (closure (ball (0 : Space n) R))]
  [IsFiniteMeasure (volume.restrict (ball (0 : Space n) R))]

theorem heat_normSquare_monotone (hn : 0 < n) (hR : 0 < R) (t : ℝ≥0)
    (x y : closure (ball (0 : Space n) R)) (hxy : ‖(x : Space n)‖ ≤ ‖(y : Space n)‖) :
    heat hn hR t normSquare x ≤ heat hn hR t normSquare y := by
  obtain ⟨k, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (Nat.ne_of_gt hn)
  apply actual_neumann_level_monotone_of_domain_eq
    (GaussianBall.quadratic_sublevel_eq_ball hR).symm
    (ClassicalPDE.radiusSquare_smooth 0) (GaussianBall.quadratic_convex (k + 1))
    isOpen_ball isBounded_ball (convex_ball _ _) (nonempty_ball.mpr hR)
    (fun _ hx => GaussianBall.quadratic_boundary_gradient_ne_zero hR hx)
    hR (Subset.rfl) (OrdinaryNeumann.weight _)
    (OrdinaryNeumann.zero_density _) (OrdinaryNeumann.zero_lipschitz _)
    (OrdinaryNeumann.zero_convex (domain_isBoundedConvex hR)) normSquare
    (by intro u v h; simpa only [normSquare, ContinuousMap.coe_mk, ClassicalPDE.radiusSquare, sub_zero] using h)
    (fun τ u v huv => heat_normSquare_radial hn hR τ u v (by
      dsimp [ClassicalPDE.radiusSquare] at huv
      simp only [sub_zero] at huv
      nlinarith [norm_nonneg (u : Space (k + 1)), norm_nonneg (v : Space (k + 1))])) t x y
  dsimp [ClassicalPDE.radiusSquare]
  simp only [sub_zero]
  exact pow_le_pow_left₀ (norm_nonneg _) hxy 2

theorem boundary_radial_deficit (hn : 0 < n) (hR : 0 < R) (t : ℝ≥0)
    (y : closure (ball (0 : Space n) R)) (hy : ‖(y : Space n)‖ = R) :
    heat hn hR t (ContinuousMap.const _ (R ^ 2) - normSquare) y ≤ 2 * R ^ 2 / (n + 2) := by
  apply radial_deficit_of_maximum hn hR t y
  intro x
  apply heat_normSquare_monotone hn hR t x y
  rw [hy]
  have hx : x.val ∈ closedBall (0 : Space n) R := (closure_ball 0 hR.ne').subset x.2
  simpa only [mem_closedBall, dist_zero_right] using hx

end FixedRadius

theorem scaled_boundary_radial_deficit
    [CompactSpace (closure (ball (0 : Space n) (2 * Real.sqrt (n : ℝ))))]
    [IsFiniteMeasure (volume.restrict (ball (0 : Space n) (2 * Real.sqrt (n : ℝ))))]
    (hn : 0 < n) (t : ℝ≥0)
    (y : closure (ball (0 : Space n) (2 * Real.sqrt (n : ℝ))))
    (hy : ‖(y : Space n)‖ = 2 * Real.sqrt (n : ℝ)) :
    heat (R := 2 * Real.sqrt (n : ℝ)) hn (GaussianBall.radius_pos hn) t
        (ContinuousMap.const _ ((2 * Real.sqrt (n : ℝ)) ^ 2) - normSquare) y ≤
      2 * (2 * Real.sqrt (n : ℝ)) ^ 2 / (n + 2) ∧
      2 * (2 * Real.sqrt (n : ℝ)) ^ 2 / (n + 2) ≤ 8 :=
  ⟨boundary_radial_deficit (R := 2 * Real.sqrt (n : ℝ)) hn (GaussianBall.radius_pos hn) t y hy,
    scaled_radial_deficit_le_eight n⟩

end HotSpots.OrdinaryBallHeat
