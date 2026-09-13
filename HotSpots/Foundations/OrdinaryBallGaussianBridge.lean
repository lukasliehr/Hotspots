import HotSpots.Foundations.OrdinaryBallGaussianLower

/-! The bounded-data heat agrees with the already constructed continuous
ball heat; the Gaussian lower estimate therefore applies to that same operator. -/
noncomputable section
set_option autoImplicit false
open MeasureTheory Set Filter Metric
open scoped Topology NNReal
namespace HotSpots.OrdinaryBallHeat
open WeightedSobolev EuclideanHeat
variable {n : ℕ} {R : ℝ}
  [CompactSpace (closure (ball (0 : Space n) R))]
  [IsFiniteMeasure (volume.restrict (ball (0 : Space n) R))]

theorem heatL2_continuous_input (hn : 0 < n) (hR : 0 < R) (t : ℝ≥0) (ht : 0 < t)
    (q : C(closure (ball (0 : Space n) R), ℝ)) :
    heatL2 hn hR t ht (closureInput (OrdinaryNeumann.weight (ball (0 : Space n) R))
      isOpen_ball isBounded_ball q) = heat hn hR t q := by
  apply closureInput_injective (OrdinaryNeumann.weight (ball (0 : Space n) R)) isOpen_ball isBounded_ball
  rw [heatL2_input]
  exact (continuousNeumannHeat_input (OrdinaryNeumann.weight (ball (0 : Space n) R)) hn
    isOpen_ball isBounded_ball (convex_ball _ _) (nonempty_ball.mpr hR)
    (OrdinaryNeumann.zero_lipschitz _) (OrdinaryNeumann.zero_convex (domain_isBoundedConvex hR))
    (OrdinaryNeumann.zero_density _) t q).symm

theorem gaussian_lower_continuous (hn : 0 < n) (hR : 0 < R) (hR2 : R ^ 2 = 4 * n)
    (q : C(closure (ball (0 : Space n) R), ℝ)) (hq : ∀ x, 0 ≤ q x ∧ q x ≤ 1)
    {T : ℝ} (hT : 0 < T) :
    (∫ y in ball (0 : Space n) R, closureExtend q y ∂ProductGaussian.probability n (2 * T).toNNReal) -
        Real.exp (-(n : ℝ) * (1 / (2 * T) - Real.log 2 / 2)) ≤
      heat hn hR T.toNNReal q ⟨0, subset_closure (mem_ball_self hR)⟩ := by
  have hqm : AEStronglyMeasurable (closureExtend q) (volume.restrict (ball (0 : Space n) R)) :=
    (bounded_continuous_memLp isOpen_ball isBounded_ball (closureExtend_continuousOn q)).1
  have hqb : ∀ᵐ x ∂volume.restrict (ball (0 : Space n) R),
      0 ≤ closureExtend q x ∧ closureExtend q x ≤ 1 := by
    filter_upwards [ae_restrict_mem isOpen_ball.measurableSet] with x hx
    rw [closureExtend_apply q (subset_closure hx)]
    exact hq ⟨x, subset_closure hx⟩
  have hh := gaussian_lower_bound hn hR hR2 hqm (hqb.mono fun _ hx => hx.1) (hqb.mono fun _ hx => hx.2)
    (closureInput (OrdinaryNeumann.weight (ball (0 : Space n) R)) isOpen_ball isBounded_ball q)
    (closureInput_ae _ _ _ q) hT
  rwa [heatL2_continuous_input] at hh

theorem gaussianBall_radius_squared (n : ℕ) : (GaussianBall.radius n) ^ 2 = 4 * (n : ℝ) := by
  simp only [GaussianBall.radius, mul_pow, Real.sq_sqrt (Nat.cast_nonneg n)]
  norm_num

end HotSpots.OrdinaryBallHeat
