import HotSpots.Regularity.SmoothHeat.ActualNeumannFiniteRealization
import HotSpots.Heat.Gradient.EigenHeatLipschitz

/-! Discharge of the sharp heat and eigenfunction gradient estimates,
using the constructed realization instead of an analytic premise. -/
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 800000
open MeasureTheory Set Filter
open scoped Topology NNReal

namespace HotSpots.WeightedSobolev
variable {d : ℕ} {D : Set (Space d)} (W : Weight D)
  (hd : 0 < d) (ho : IsOpen D) (hb : Bornology.IsBounded D) (hc : Convex ℝ D) (hn : D.Nonempty)
include hd ho hb hc hn

theorem actual_neumann_heat_gradient
    {U : Space d → ℝ} {L : ℝ≥0} (hL : LipschitzOnWith L U D) (hUc : ConvexOn ℝ D U)
    (hw : ∀ᵐ x ∂volume.restrict D, (W.density x : ℝ) = Real.exp (-U x))
    (t : ℝ≥0) (ht : 0 < t) (f : ScalarL2 W) (hf : MemLp f (⊤ : ENNReal) W.measure) :
    ClosureLipschitz W
      ⟨(eLpNorm f (⊤ : ENNReal) W.measure).toReal / Real.sqrt (2 * (t : ℝ)), by positivity⟩
      (eLpNorm f (⊤ : ENNReal) W.measure).toReal (neumannHeat W hd ho hb hc hn t f) ∧
    eLpNorm (gradientMap W (neumannHeatLift W hd ho hb hc hn t ht f)) (⊤ : ENNReal) W.measure ≤
      ENNReal.ofReal ((eLpNorm f (⊤ : ENNReal) W.measure).toReal / Real.sqrt (2 * (t : ℝ))) :=
  convex_heat_gradient_reduction W hd ho hb hc hn (smoothHeatPremise d hd) hL hUc hw t ht f hf

theorem actual_neumann_eigen_gradient
    {U : Space d → ℝ} {L : ℝ≥0} (hL : LipschitzOnWith L U D) (hUc : ConvexOn ℝ D U)
    (hw : ∀ᵐ x ∂volume.restrict D, (W.density x : ℝ) = Real.exp (-U x))
    {ν : ℝ} (hν : 0 < ν) {u : graph W} (hu : IsFormEigenfunction W ν u) :
    ClosureLipschitz W
      ⟨Real.sqrt (Real.exp 1 * ν) * (eLpNorm (scalarMap W u) (⊤ : ENNReal) W.measure).toReal, by positivity⟩
      (eLpNorm (scalarMap W u) (⊤ : ENNReal) W.measure).toReal (scalarMap W u) ∧
    eLpNorm (gradientMap W u) (⊤ : ENNReal) W.measure ≤
      ENNReal.ofReal (Real.sqrt (Real.exp 1 * ν) *
        (eLpNorm (scalarMap W u) (⊤ : ENNReal) W.measure).toReal) := by
  have h := actual_eigen_gradient_reduction W hd ho hb hc hn (smoothHeatPremise d hd) hL hUc hw hν hu
  refine ⟨h, ?_⟩
  simpa only [eLpNorm_exponent_top] using! eLpNormEssSup_le_of_ae_bound
    (graph_gradient_bound_of_closure_lipschitz W ho hb u h)

end HotSpots.WeightedSobolev
