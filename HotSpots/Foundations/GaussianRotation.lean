import HotSpots.Foundations.GaussianIntegrationByParts

/-! Transfer the canonical product Gaussian identities to independent random variables. -/

noncomputable section
set_option autoImplicit false
open MeasureTheory ProbabilityTheory Set Filter
open scoped Topology

namespace HotSpots.StandardGaussian

theorem rotatedFirst_continuous (d : ℕ) (t : ℝ) : Continuous (rotatedFirst d t) := by
  unfold rotatedFirst
  fun_prop

theorem rotatedFirst_integral (d : ℕ) (t : ℝ) {E : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E] {F : Space d → E}
    (hF : AEStronglyMeasurable F (probability d)) :
    (∫ z, F (rotatedFirst d t z) ∂(probability d).prod (probability d)) =
      ∫ x, F x ∂probability d := by
  have hm : AEStronglyMeasurable F
      (((probability d).prod (probability d)).map (rotatedFirst d t)) := by
    rwa [rotatedFirst_map]
  have h := integral_map (rotatedFirst_continuous d t).aemeasurable hm
  rw [rotatedFirst_map] at h
  exact h.symm

section Independent

variable {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} [IsFiniteMeasure μ]
    {d : ℕ} {X Y : Ω → Space d}
    (hXm : AEMeasurable X μ) (hYm : AEMeasurable Y μ) (hind : IndepFun X Y μ)
    (hX : μ.map X = probability d) (hY : μ.map Y = probability d)

include hXm hYm hind hX hY

theorem independent_joint_map :
    μ.map (fun ω => (X ω, Y ω)) = (probability d).prod (probability d) := by
  rw [hind.map_prod_eq_prod_map_map hXm hYm, hX, hY]

theorem independent_rotated_map (t : ℝ) :
    μ.map (fun ω => Real.cos t • X ω + Real.sin t • Y ω) = probability d := by
  change μ.map (rotatedFirst d t ∘ (fun ω => (X ω, Y ω))) = _
  rw [← AEMeasurable.map_map_of_aemeasurable (rotatedFirst_continuous d t).aemeasurable
    (hXm.prodMk hYm), independent_joint_map hXm hYm hind hX hY, rotatedFirst_map]

theorem independent_polynomial_integrable (P : Polynomial ℝ) :
    Integrable (fun ω => P.eval (‖X ω‖ + ‖Y ω‖)) μ := by
  have hi : Integrable (fun z : Space d × Space d => P.eval (‖z.1‖ + ‖z.2‖))
      (μ.map (fun ω => (X ω, Y ω))) := by
    rw [independent_joint_map hXm hYm hind hX hY]
    exact product_polynomial_integrable d P
  exact hi.comp_aemeasurable (hXm.prodMk hYm)

end Independent

theorem second_moment_of_map {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    {d : ℕ} {X : Ω → Space d} (hXm : AEMeasurable X μ) (hX : μ.map X = probability d) :
    (∫ ω, ‖X ω‖ ^ 2 ∂μ) = (d : ℝ) := by
  have hm : AEStronglyMeasurable (fun x : Space d => ‖x‖ ^ 2) (μ.map X) := by fun_prop
  have hi := integral_map hXm hm
  rw [hX, second_moment] at hi
  exact hi.symm

end HotSpots.StandardGaussian
