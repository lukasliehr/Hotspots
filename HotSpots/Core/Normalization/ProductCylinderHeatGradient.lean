import HotSpots.Core.Normalization.ProductCylinderSeparatedGraph
import HotSpots.Core.Normalization.ProductCylinderSeparatedHeat
import HotSpots.Core.Normalization.CylinderHeatDerivative
import HotSpots.Heat.Gradient.NeumannHeatGradient

/-! The actual product heat lift has the separated weak gradient, by injectivity of the scalar graph map. -/
noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1600000
open MeasureTheory Set Filter
open scoped NNReal
namespace HotSpots.ProductCylinderWeight
open WeightedSobolev
variable {n : ℕ} {A : ℝ} {B : Set (Space n)} (hA : 0 < A) (ho : IsOpen B)
  (hb : Bornology.IsBounded B) (hc : Convex ℝ B) (hn : B.Nonempty)
  (WI : Weight (Interval.domain A)) (WB : Weight B)
  [IsProbabilityMeasure WI.measure] [IsProbabilityMeasure WB.measure]

theorem separatedGraph_scalar_eq {f g : ℝ → ℝ}
    (hf : ContinuousOn f (Icc 0 A)) (hg : ContinuousOn g (Icc 0 A))
    (hderiv : ∀ t ∈ Ioo 0 A, HasDerivAt f (g t) t) (hd : SmoothGraphDensity WB) (v : graph WB)
    (F : ScalarL2 WI) (hF : F =ᵐ[WI.measure] (fun x => f (RealLine.coordinate x))) :
    scalarMap (productWeight WI WB) (separatedGraph hA ho hb hc hn WI WB hf hg hderiv hd v) =
      separated WI WB F (scalarMap WB v) := by
  apply Lp.ext
  have hi := ((measurePreserving_fst (μ := WI.measure) (ν := WB.measure)).comp
    (coordinate_weighted WI WB)).quasiMeasurePreserving.ae_eq hF
  filter_upwards [separatedGraph_scalar hA ho hb hc hn WI WB hf hg hderiv hd v,
    separated_ae WI WB F (scalarMap WB v), hi] with z hz he hfz
  simp only [Function.comp_apply, coordinate_apply, RealLine.coordinate_point] at hfz
  rw [hz, he]
  simp only [coordinate_apply]
  rw [hfz]
  rfl

omit [IsProbabilityMeasure WI.measure] in
theorem heatCurveLift_eq_separatedGraph {a ε : ℝ} (hnDim : 0 < n) (hd : SmoothGraphDensity WB)
    (F : ScalarL2 (intervalWeight hA a ε)) (G : ScalarL2 WB) {t : ℝ} (ht : 0 < t)
    {f g : ℝ → ℝ} (hf : ContinuousOn f (Icc 0 A)) (hg : ContinuousOn g (Icc 0 A))
    (hderiv : ∀ x ∈ Ioo 0 A, HasDerivAt f (g x) x)
    (hF : Interval.mixedHeat hA (intervalWeight hA a ε) t.toNNReal F =ᵐ[(intervalWeight hA a ε).measure]
      (fun x => f (RealLine.coordinate x))) :
    (Cylinder.heatCurveLift hA ho hb hc hn (productWeight (intervalWeight hA a ε) WB)
      (separated (intervalWeight hA a ε) WB F G) t).val =
    separatedGraph hA ho hb hc hn (intervalWeight hA a ε) WB hf hg hderiv hd
      (neumannHeatLift WB hnDim ho hb hc hn t.toNNReal (Real.toNNReal_pos.mpr ht) G) := by
  apply scalarMap_injective _ (Cylinder.domain_open ho)
  rw [Cylinder.heatCurveLift_scalar hA ho hb hc hn _ _ ht]
  rw [separatedGraph_scalar_eq hA ho hb hc hn _ WB hf hg hderiv hd _ _ hF, neumannHeatLift_scalar]
  exact mixedHeat_separated WB hA ho hb hc hn hnDim hd t.toNNReal F G

end HotSpots.ProductCylinderWeight
