import HotSpots.Core.Normalization.GaussianCylinderDensity

/-! Integrability of Gaussian transverse means of product-cylinder L2 data. -/
noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1000000
open MeasureTheory Set
open scoped NNReal
namespace HotSpots.GaussianPairing
open WeightedSobolev ProductCylinderWeight

theorem cylinderDensity_mean_integrable {n : ℕ} {A : ℝ} (hA : 0 < A) (ε : ℝ) (hn : 0 < n)
    {v : ℝ≥0} (hv : 0 < v)
    (f : ScalarL2 (CoreProduct.weight hA ε hn (GaussianBall.radius_pos hn)))
    (F : Space (n + 1) → ℝ)
    (hf : f =ᵐ[(CoreProduct.weight hA ε hn (GaussianBall.radius_pos hn)).measure] F) :
    IntegrableOn (fun y => ProductGaussian.density n v y *
      ∫ x, F (Cylinder.point n (RealLine.coordinate x, y)) ∂(intervalWeight hA 2 ε).measure)
      (GaussianBall.ouDomain n) := by
  let WI := intervalWeight hA 2 ε
  let WB := GaussianBall.ouWeight hn
  letI : IsProbabilityMeasure WB.measure := GaussianBall.weight_isProbability n hn (GaussianBall.radius_pos hn)
  let V := CoreProduct.weight hA ε hn (GaussianBall.radius_pos hn)
  let r := densityRatio n (GaussianBall.radius n) v
  have he : (fun z => cylinderDensity hA ε hn v z * f z) =ᵐ[V.measure]
      (fun z => r (Cylinder.transverse n z) * F z) := by
    filter_upwards [cylinderDensity_ae hA ε hn v, hf] with z hρ hf
    rw [hρ, hf]
  have hi : Integrable (fun z => r (Cylinder.transverse n z) * F z) V.measure :=
    ((Lp.memLp (cylinderDensity hA ε hn v)).integrable_mul (Lp.memLp f)).congr he
  have hp := ((point_weighted WI WB).integrable_comp_of_integrable hi).integral_prod_right
  have hs : (fun y => ∫ x, r (Cylinder.transverse n (point n (x, y))) *
      F (point n (x, y)) ∂WI.measure) =
      (fun y => r y * ∫ x, F (Cylinder.point n (RealLine.coordinate x, y)) ∂WI.measure) := by
    funext y
    simp only [point_apply, cylinder_point_transverse]
    exact integral_const_mul _ _
  change Integrable (fun y => ∫ x, r (Cylinder.transverse n (point n (x, y))) * F (point n (x, y)) ∂WI.measure) WB.measure at hp
  rw [hs] at hp
  have hwd : (fun y => (WB.density y : ℝ)) =ᵐ[volume.restrict (GaussianBall.ouDomain n)]
      GaussianBall.normalizedDensity n (GaussianBall.radius n) :=
    Filter.Eventually.of_forall (GaussianBall.weight_real_density n hn (GaussianBall.radius_pos hn))
  apply ((WB.integrable_real_density_iff hwd _).mp hp).congr
  filter_upwards [] with y
  change GaussianBall.normalizedDensity n (GaussianBall.radius n) y *
    (densityRatio n (GaussianBall.radius n) v y * _) = _
  rw [← mul_assoc, mul_comm (GaussianBall.normalizedDensity n (GaussianBall.radius n) y),
    densityRatio_mul_normalizedDensity n hn (GaussianBall.radius_pos hn) hv y]

end HotSpots.GaussianPairing
