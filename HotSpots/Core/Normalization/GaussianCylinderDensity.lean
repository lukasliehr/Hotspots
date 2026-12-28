import HotSpots.Core.Normalization.GaussianDensityMass
import HotSpots.Core.Normalization.CoreProductSurvivalHeat
import HotSpots.Core.Normalization.ProductCylinderHeatPairing

/-! Gaussian transverse densities as positive tests on the reference product cylinder. -/
noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1400000
open MeasureTheory Set Filter Metric
open scoped NNReal
namespace HotSpots.GaussianPairing
open WeightedSobolev Cylinder ProductCylinderWeight
variable {n : ℕ} {A : ℝ} (hA : 0 < A) (ε : ℝ) (hn : 0 < n)

local instance cylinder_ouWeight_probability : IsProbabilityMeasure (GaussianBall.ouWeight hn).measure :=
  GaussianBall.weight_isProbability n hn (GaussianBall.radius_pos hn)

def cylinderDensity (v : ℝ≥0) : ScalarL2 (CoreProduct.weight hA ε hn (GaussianBall.radius_pos hn)) :=
  CoreProduct.transverseDatum hA ε hn (GaussianBall.radius_pos hn) (densityL2 hn v)

theorem cylinderDensity_ae (v : ℝ≥0) : cylinderDensity hA ε hn v =ᵐ[
    (CoreProduct.weight hA ε hn (GaussianBall.radius_pos hn)).measure]
      (fun z => densityRatio n (GaussianBall.radius n) v (transverse n z)) := by
  have hdata := CoreProduct.transverseDatum_ae hA ε hn (GaussianBall.radius_pos hn) (densityL2 hn v)
  have hrep := (transverse_weighted (intervalWeight hA 2 ε) (GaussianBall.ouWeight hn)).quasiMeasurePreserving.ae_eq
    (densityL2_ae hn v)
  exact hdata.trans hrep

theorem cylinderDensity_nonneg (v : ℝ≥0) : ∀ᵐ z ∂(CoreProduct.weight hA ε hn (GaussianBall.radius_pos hn)).measure,
    0 ≤ cylinderDensity hA ε hn v z := by
  filter_upwards [cylinderDensity_ae hA ε hn v] with z hz
  rw [hz]
  exact (densityRatio_pos n (GaussianBall.radius n) v (transverse n z)).le

theorem cylinderDensity_inner {v : ℝ≥0} (hv : 0 < v)
    (f : ScalarL2 (CoreProduct.weight hA ε hn (GaussianBall.radius_pos hn)))
    (F : Space (n + 1) → ℝ)
    (hf : f =ᵐ[(CoreProduct.weight hA ε hn (GaussianBall.radius_pos hn)).measure] F) :
    inner ℝ (cylinderDensity hA ε hn v) f =
      ∫ y in GaussianBall.ouDomain n, ProductGaussian.density n v y *
        ∫ x, F (Cylinder.point n (RealLine.coordinate x, y)) ∂(intervalWeight hA 2 ε).measure := by
  let WI := intervalWeight hA 2 ε
  let WB := GaussianBall.ouWeight hn
  let V := CoreProduct.weight hA ε hn (GaussianBall.radius_pos hn)
  let r := densityRatio n (GaussianBall.radius n) v
  have he : (fun z => cylinderDensity hA ε hn v z * f z) =ᵐ[V.measure]
      (fun z => r (transverse n z) * F z) := by
    filter_upwards [cylinderDensity_ae hA ε hn v, hf] with z hρ hf
    rw [hρ, hf]
  have hi : Integrable (fun z => r (transverse n z) * F z) V.measure :=
    ((Lp.memLp (cylinderDensity hA ε hn v)).integrable_mul (Lp.memLp f)).congr he
  rw [scalar_inner_integral, integral_congr_ae he]
  change (∫ z, r (transverse n z) * F z ∂(productWeight WI WB).measure) = _
  rw [integral_base WI WB hi]
  have hsplit : (fun y => ∫ x, r (transverse n (ProductCylinderWeight.point n (x, y))) *
      F (ProductCylinderWeight.point n (x, y)) ∂WI.measure) =
      (fun y => r y * ∫ x, F (Cylinder.point n (RealLine.coordinate x, y)) ∂WI.measure) := by
    funext y
    simp only [ProductCylinderWeight.point_apply, ProductCylinderWeight.cylinder_point_transverse]
    exact integral_const_mul _ _
  rw [hsplit]
  have hwd : (fun y => (WB.density y : ℝ)) =ᵐ[volume.restrict (GaussianBall.ouDomain n)]
      GaussianBall.normalizedDensity n (GaussianBall.radius n) :=
    Filter.Eventually.of_forall (GaussianBall.weight_real_density n hn (GaussianBall.radius_pos hn))
  rw [WB.integral_real_density hwd]
  apply integral_congr_ae
  filter_upwards [] with y
  change GaussianBall.normalizedDensity n (GaussianBall.radius n) y *
      (densityRatio n (GaussianBall.radius n) v y * _) = _
  rw [← mul_assoc, mul_comm (GaussianBall.normalizedDensity n (GaussianBall.radius n) y),
    densityRatio_mul_normalizedDensity n hn (GaussianBall.radius_pos hn) hv y]

theorem cylinderDensity_transverse_heat_le {v : ℝ≥0} (hv : 0 < v)
    (g : ScalarL2 (GaussianBall.ouWeight hn))
    (hg : ∀ᵐ y ∂(GaussianBall.ouWeight hn).measure, 0 ≤ g y) (t : ℝ≥0) :
    inner ℝ (cylinderDensity hA ε hn v)
      (mixedHeat hA isOpen_ball isBounded_ball (convex_ball _ _) (nonempty_ball.mpr (GaussianBall.radius_pos hn))
        (CoreProduct.weight hA ε hn (GaussianBall.radius_pos hn)) t
        (CoreProduct.transverseDatum hA ε hn (GaussianBall.radius_pos hn) g)) ≤
      ∫ y in GaussianBall.ouDomain n, ProductGaussian.density n v y *
        neumannHeat (GaussianBall.ouWeight hn) hn isOpen_ball isBounded_ball (convex_ball _ _)
          (nonempty_ball.mpr (GaussianBall.radius_pos hn)) t g y := by
  let W := GaussianBall.ouWeight hn
  let hd := smoothGraphDensity_convex W isOpen_ball isBounded_ball (convex_ball _ _)
    (nonempty_ball.mpr (GaussianBall.radius_pos hn))
  exact (transverse_heat_pairing_le W hA isOpen_ball isBounded_ball (convex_ball _ _)
    (nonempty_ball.mpr (GaussianBall.radius_pos hn)) hn hd (densityL2 hn v) g
    (densityL2_nonneg hn v) hg t).trans_eq (densityL2_inner hn hv _)

end HotSpots.GaussianPairing
