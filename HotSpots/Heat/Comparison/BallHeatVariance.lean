import HotSpots.Heat.Comparison.ActualHeatVariance
import HotSpots.Core.ProductMixing.GaussianBallGeometry
import HotSpots.Barrel.HeatLift.OrdinaryNeumannHeatLift

/-! The dimension-independent sharp variance bound for ordinary reflecting
heat on the actual Euclidean ball. -/

noncomputable section
set_option autoImplicit false
open MeasureTheory Set Metric
open scoped Topology ContDiff NNReal

namespace HotSpots.WeightedSobolev

theorem actual_neumann_variance_of_domain_eq
    {n : ℕ} {D : Set (Space (n + 1))} {q U : Space (n + 1) → ℝ} {c : ℝ}
    (hD : D = {x | q x < c})
    (hq : ContDiff ℝ ∞ q) (hqc : ConvexOn ℝ univ q)
    (ho : IsOpen D) (hb : Bornology.IsBounded D) (hc : Convex ℝ D) (hn : D.Nonempty)
    (hg : ∀ x, q x = c → gradient q x ≠ 0)
    (hU : ContDiff ℝ ∞ U) (hUcGlobal : ConvexOn ℝ univ U)
    (W : Weight D)
    (hw : ∀ᵐ x ∂volume.restrict D, (W.density x : ℝ) = Real.exp (-U x))
    {LU : ℝ≥0} (hUL : LipschitzOnWith LU U D) (hUc : ConvexOn ℝ D U)
    [CompactSpace (closure D)] [IsFiniteMeasure (volume.restrict D)]
    {L : ℝ≥0} (f : C(closure D, ℝ)) (hf : LipschitzWith L f) (t : ℝ≥0) :
    let T := continuousNeumannHeat W (Nat.succ_pos n) ho hb hc hn hUL hUc hw
    ∀ x, 0 ≤ T t (f ^ 2) x - (T t f x) ^ 2 ∧
      T t (f ^ 2) x - (T t f x) ^ 2 ≤ 2 * (t : ℝ) * (L : ℝ) ^ 2 := by
  subst D
  exact actual_neumann_variance hq hqc hb hn hg hU hUcGlobal W hw hUL hUc f hf t

end HotSpots.WeightedSobolev

namespace HotSpots.OrdinaryBallHeat
open WeightedSobolev
variable {n : ℕ} {R : ℝ}

theorem domain_isBoundedConvex (hR : 0 < R) :
    IsBoundedConvexDomain (ball (0 : Space n) R) :=
  ⟨nonempty_ball.mpr hR, isOpen_ball, isBounded_ball, convex_ball _ _⟩

variable [CompactSpace (closure (ball (0 : Space n) R))]
  [IsFiniteMeasure (volume.restrict (ball (0 : Space n) R))]

def heat (hn : 0 < n) (hR : 0 < R) (t : ℝ≥0) :
    C(closure (ball (0 : Space n) R), ℝ) →L[ℝ] C(closure (ball (0 : Space n) R), ℝ) :=
  continuousNeumannHeat (OrdinaryNeumann.weight (ball (0 : Space n) R)) hn
    isOpen_ball isBounded_ball (convex_ball _ _) (nonempty_ball.mpr hR)
    (OrdinaryNeumann.zero_lipschitz _) (OrdinaryNeumann.zero_convex (domain_isBoundedConvex hR))
    (OrdinaryNeumann.zero_density _ ) t

theorem variance (hn : 0 < n) (hR : 0 < R) {L : ℝ≥0}
    (f : C(closure (ball (0 : Space n) R), ℝ)) (hf : LipschitzWith L f) (t : ℝ≥0) :
    ∀ x, 0 ≤ heat hn hR t (f ^ 2) x - (heat hn hR t f x) ^ 2 ∧
      heat hn hR t (f ^ 2) x - (heat hn hR t f x) ^ 2 ≤ 2 * (t : ℝ) * (L : ℝ) ^ 2 := by
  obtain ⟨k, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (Nat.ne_of_gt hn)
  exact actual_neumann_variance_of_domain_eq (GaussianBall.quadratic_sublevel_eq_ball hR).symm
    (ClassicalPDE.radiusSquare_smooth 0) (GaussianBall.quadratic_convex (k + 1))
    isOpen_ball isBounded_ball (convex_ball _ _) (nonempty_ball.mpr hR)
    (fun _ hx => GaussianBall.quadratic_boundary_gradient_ne_zero hR hx)
    contDiff_const (convexOn_const 0 convex_univ) (OrdinaryNeumann.weight _)
    (OrdinaryNeumann.zero_density _) (OrdinaryNeumann.zero_lipschitz _)
    (OrdinaryNeumann.zero_convex (domain_isBoundedConvex hR)) f hf t

end HotSpots.OrdinaryBallHeat
