import HotSpots.Foundations.GaussianDirichletLower
import HotSpots.Foundations.GaussianProductKernel
import HotSpots.Foundations.DirichletNeumannDomination
import HotSpots.Foundations.BallHeatVariance

/-! The actual ordinary ball heat, including bounded measurable initial
data, dominates the free Gaussian integral minus the explicit boundary error. -/
noncomputable section
set_option autoImplicit false
open MeasureTheory Set Filter Metric
open scoped Topology NNReal
namespace HotSpots.OrdinaryBallHeat
open WeightedSobolev EuclideanHeat
variable {n : ℕ} {R : ℝ}
  [CompactSpace (closure (ball (0 : Space n) R))]
  [IsFiniteMeasure (volume.restrict (ball (0 : Space n) R))]

def heatL2 (hn : 0 < n) (hR : 0 < R) (t : ℝ≥0) (ht : 0 < t) :
    ScalarL2 (OrdinaryNeumann.weight (ball (0 : Space n) R)) →L[ℝ]
      C(closure (ball (0 : Space n) R), ℝ) :=
  heatClosureLift (OrdinaryNeumann.weight (ball (0 : Space n) R)) hn
    isOpen_ball isBounded_ball (convex_ball _ _) (nonempty_ball.mpr hR)
    (OrdinaryNeumann.zero_lipschitz _) (OrdinaryNeumann.zero_convex (domain_isBoundedConvex hR))
    (OrdinaryNeumann.zero_density _) t ht

theorem heatL2_input (hn : 0 < n) (hR : 0 < R) (t : ℝ≥0) (ht : 0 < t)
    (f : ScalarL2 (OrdinaryNeumann.weight (ball (0 : Space n) R))) :
    closureInput (OrdinaryNeumann.weight (ball (0 : Space n) R)) isOpen_ball isBounded_ball
      (heatL2 hn hR t ht f) =
      neumannHeat (OrdinaryNeumann.weight (ball (0 : Space n) R)) hn
        isOpen_ball isBounded_ball (convex_ball _ _) (nonempty_ball.mpr hR) t f :=
  heatClosureLift_input _ _ _ _ _ _ _ _ _ _ _ _

theorem gaussian_lower_barrier (hn : 0 < n) (hR : 0 < R)
    {q : Space n → ℝ} (hq : AEStronglyMeasurable q (volume.restrict (ball (0 : Space n) R)))
    (h0 : ∀ᵐ x ∂volume.restrict (ball (0 : Space n) R), 0 ≤ q x)
    (h1 : ∀ᵐ x ∂volume.restrict (ball (0 : Space n) R), q x ≤ 1)
    (f : ScalarL2 (OrdinaryNeumann.weight (ball (0 : Space n) R)))
    (hf : f =ᵐ[(OrdinaryNeumann.weight (ball (0 : Space n) R)).measure] q)
    {T : ℝ} (hT : 0 < T) :
    (∫ y in ball (0 : Space n) R, q y ∂ProductGaussian.probability n (2 * T).toNNReal) -
        interiorBarrier n (1 / (8 * T)) R T 0 ≤
      heatL2 hn hR T.toNNReal (by positivity) f ⟨0, subset_closure (mem_ball_self hR)⟩ := by
  let D := ball (0 : Space n) R
  let W := OrdinaryNeumann.weight D
  let μ := dataMeasure D q
  letI : IsFiniteMeasure μ := dataMeasure_finite isBounded_ball h1
  have hθ : 0 ≤ 1 / (8 * T) := by positivity
  have hterm : 4 * (1 / (8 * T)) * T = (1 : ℝ) / 2 := by field_simp; ring
  have hden (t : ℝ) (ht : t ∈ Ioc 0 T) : 0 < 1 - 4 * (1 / (8 * T)) * t := by
    have hs := mul_le_mul_of_nonneg_left ht.2 (show 0 ≤ 4 * (1 / (8 * T)) by positivity)
    rw [hterm] at hs
    linarith
  have hfrontier (x : Space n) (hx : x ∈ frontier D) : ‖x‖ = R := by
    change x ∈ frontier (ball (0 : Space n) R) at hx
    rw [frontier, isOpen_ball.interior_eq] at hx
    have hcl : x ∈ closedBall (0 : Space n) R :=
      closure_minimal ball_subset_closedBall isClosed_closedBall hx.1
    have hle : ‖x‖ ≤ R := by simpa only [mem_closedBall, dist_zero_right] using hcl
    have hge : R ≤ ‖x‖ := by simpa only [mem_ball, dist_zero_right, not_lt] using hx.2
    exact le_antisymm hle hge
  have hdir := gaussian_minus_barrier_le_dirichlet hn (domain_isBoundedConvex hR)
    hq h0 h1 f hf hθ hT hden hfrontier
  have hf0 : ∀ᵐ x ∂W.measure, 0 ≤ f x := by
    filter_upwards [hf, W.ae_iff.mpr h0] with x hx hy
    rwa [hx]
  have hdom := Dirichlet.heat_le_neumann W hn isOpen_ball isBounded_ball
    (convex_ball _ _) (nonempty_ball.mpr hR) T.toNNReal f hf0
  have htNN : 0 < T.toNNReal := by positivity
  let P := heatL2 hn hR T.toNNReal htNN f
  have hp : neumannHeat W hn isOpen_ball isBounded_ball (convex_ball _ _)
      (nonempty_ball.mpr hR) T.toNNReal f =ᵐ[W.measure] closureExtend P := by
    rw [← heatL2_input hn hR T.toNNReal htNN f]
    exact closureInput_ae W isOpen_ball isBounded_ball P
  have hae : ∀ᵐ x ∂volume.restrict D,
      measureIntegral μ T x - interiorBarrier n (1 / (8 * T)) R T x ≤ closureExtend P x := by
    apply W.ae_iff.mp
    filter_upwards [hdir, hdom, hp] with x hx hy hz
    exact (hx.trans hy).trans_eq hz
  have hcont : ContinuousOn
      (fun x => measureIntegral μ T x - interiorBarrier n (1 / (8 * T)) R T x) (closure D) :=
    ((measureIntegral_contDiff μ isBounded_ball.isCompact_closure (dataMeasure_support isOpen_ball q) hT).continuous.sub
      (interiorBarrier_contDiff n (1 / (8 * T)) R T).continuous).continuousOn
  have hz := StatementAudit.closure_le_of_ae isOpen_ball hcont (closureExtend_continuousOn P) hae
    0 (subset_closure (mem_ball_self hR))
  rw [dataMeasure_at_zero_productGaussian isOpen_ball hq h0 hT,
    closureExtend_apply P (subset_closure (mem_ball_self hR))] at hz
  exact hz

theorem gaussian_lower_bound (hn : 0 < n) (hR : 0 < R) (hR2 : R ^ 2 = 4 * n)
    {q : Space n → ℝ} (hq : AEStronglyMeasurable q (volume.restrict (ball (0 : Space n) R)))
    (h0 : ∀ᵐ x ∂volume.restrict (ball (0 : Space n) R), 0 ≤ q x)
    (h1 : ∀ᵐ x ∂volume.restrict (ball (0 : Space n) R), q x ≤ 1)
    (f : ScalarL2 (OrdinaryNeumann.weight (ball (0 : Space n) R)))
    (hf : f =ᵐ[(OrdinaryNeumann.weight (ball (0 : Space n) R)).measure] q)
    {T : ℝ} (hT : 0 < T) :
    (∫ y in ball (0 : Space n) R, q y ∂ProductGaussian.probability n (2 * T).toNNReal) -
        Real.exp (-(n : ℝ) * (1 / (2 * T) - Real.log 2 / 2)) ≤
      heatL2 hn hR T.toNNReal (by positivity) f ⟨0, subset_closure (mem_ball_self hR)⟩ := by
  have hh := gaussian_lower_barrier hn hR hq h0 h1 f hf hT
  rwa [interiorBarrier_terminal n hT hR2] at hh

end HotSpots.OrdinaryBallHeat
