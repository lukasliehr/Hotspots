import HotSpots.Core.Normalization.CoreProductSurvivalHeat

/-! The reference survival heat has a nonnegative axial slope and the exact Gaussian transverse gradient. -/
noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1600000
open MeasureTheory Set Filter Metric
open scoped NNReal
namespace HotSpots.CoreProduct
open Cylinder WeightedSobolev ProductCylinderWeight
variable {n : ℕ} {A R : ℝ} (hA : 0 < A) (ε : ℝ) (hn : 0 < n) (hR : 0 < R)

theorem heat_transverseDatum_gradient (G : ScalarL2 (GaussianBall.weight n hn hR)) {t : ℝ} (ht : 0 < t) :
    ∃ q : ℝ → ℝ, (∀ x ∈ Icc 0 A, 0 ≤ q x) ∧
      gradientMap (weight hA ε hn hR)
        (heatCurveLift hA isOpen_ball isBounded_ball (convex_ball _ _) (nonempty_ball.mpr hR)
          (weight hA ε hn hR) (transverseDatum hA ε hn hR G) t).val =ᵐ[(weight hA ε hn hR).measure]
      (fun z => Interval.survivalValue hA (intervalWeight hA 2 ε) t.toNNReal (Real.toNNReal_pos.mpr ht) (axial n z) •
        transverseLift n (gradientMap (GaussianBall.weight n hn hR)
          (neumannHeatLift (GaussianBall.weight n hn hR) hn isOpen_ball isBounded_ball (convex_ball _ _)
            (nonempty_ball.mpr hR) t.toNNReal (Real.toNNReal_pos.mpr ht) G) (transverse n z)) +
        neumannHeat (GaussianBall.weight n hn hR) hn isOpen_ball isBounded_ball (convex_ball _ _)
          (nonempty_ball.mpr hR) t.toNNReal G (transverse n z) • axialGradient n q z) := by
  let WI := intervalWeight hA 2 ε
  let WB := GaussianBall.weight n hn hR
  let f := Interval.survivalValue hA WI t.toNNReal (Real.toNNReal_pos.mpr ht)
  obtain ⟨q, hq, hdq, _⟩ := IntervalPerturbation.probability_survival_derivative hA 2 ε t.toNNReal (Real.toNNReal_pos.mpr ht)
  have hf : ContinuousOn f (Icc 0 A) := Interval.mixedHeatValue_continuous hA WI _ _ _
  have hderiv : ∀ x ∈ Ioo 0 A, HasDerivAt f (q x) x := by
    intro x hx
    exact ((hdq x (Ioo_subset_Icc_self hx)).1).hasDerivAt (Icc_mem_nhds hx.1 hx.2)
  let hd := smoothGraphDensity_convex WB isOpen_ball isBounded_ball (convex_ball _ _) (nonempty_ball.mpr hR)
  have he := heatCurveLift_eq_separatedGraph hA isOpen_ball isBounded_ball (convex_ball _ _)
    (nonempty_ball.mpr hR) WB hn hd (FiniteMean.oneL2 WI.measure) G ht hf hq hderiv
    (IntervalPerturbation.probability_survival_ae hA 2 ε _ (Real.toNNReal_pos.mpr ht))
  refine ⟨q, fun x hx => (hdq x hx).2, ?_⟩
  change gradientMap (productWeight WI WB)
    (heatCurveLift hA isOpen_ball isBounded_ball (convex_ball _ _) (nonempty_ball.mpr hR)
      (productWeight WI WB) (separated WI WB (FiniteMean.oneL2 WI.measure) G) t).val =ᵐ[_] _
  rw [he]
  have hg := separatedGraph_gradient hA isOpen_ball isBounded_ball (convex_ball _ _) (nonempty_ball.mpr hR)
    WI WB hf hq hderiv hd (neumannHeatLift WB hn isOpen_ball isBounded_ball (convex_ball _ _)
      (nonempty_ball.mpr hR) t.toNNReal (Real.toNNReal_pos.mpr ht) G)
  rw [neumannHeatLift_scalar] at hg
  exact hg

end HotSpots.CoreProduct
