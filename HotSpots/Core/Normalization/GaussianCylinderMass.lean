import HotSpots.Core.Normalization.GaussianCylinderDensity

/-! Gaussian cylinder tests have mass at most one and preserve bounds on representatives. -/
noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 800000
open MeasureTheory Set Filter Metric
open scoped NNReal
namespace HotSpots.GaussianPairing
open WeightedSobolev ProductCylinderWeight
variable {n : ℕ} {A : ℝ} (hA : 0 < A) (ε : ℝ) (hn : 0 < n)

local instance mass_ou_probability : IsProbabilityMeasure (GaussianBall.ouWeight hn).measure :=
  GaussianBall.weight_isProbability n hn (GaussianBall.radius_pos hn)
local instance mass_cylinder_probability : IsProbabilityMeasure (CoreProduct.weight hA ε hn (GaussianBall.radius_pos hn)).measure :=
  productWeight_isProbability (intervalWeight hA 2 ε) (GaussianBall.ouWeight hn)

theorem cylinderDensity_inner_one {v : ℝ≥0} (hv : 0 < v) :
    inner ℝ (cylinderDensity hA ε hn v)
      (FiniteMean.oneL2 (CoreProduct.weight hA ε hn (GaussianBall.radius_pos hn)).measure) =
      (ProductGaussian.probability n v).real (GaussianBall.ouDomain n) := by
  rw [cylinderDensity_inner hA ε hn hv _ (fun _ => 1) (FiniteMean.oneL2_ae _)]
  simp only [integral_const, probReal_univ, smul_eq_mul, one_mul, mul_one]
  exact (productGaussian_real_eq_setIntegral hv.ne' (GaussianBall.ouDomain_open n).measurableSet).symm

theorem cylinderDensity_inner_le {v : ℝ≥0} (hv : 0 < v)
    (f : ScalarL2 (CoreProduct.weight hA ε hn (GaussianBall.radius_pos hn))) {M : ℝ} (hM : 0 ≤ M)
    (hf : ∀ᵐ z ∂(CoreProduct.weight hA ε hn (GaussianBall.radius_pos hn)).measure, f z ≤ M) :
    inner ℝ (cylinderDensity hA ε hn v) f ≤ M := by
  have hh := OrderL2.inner_le_constant _ f (cylinderDensity_nonneg hA ε hn v) hf
  rw [cylinderDensity_inner_one hA ε hn hv] at hh
  exact hh.trans ((mul_le_mul_of_nonneg_left measureReal_le_one hM).trans_eq (mul_one _))

end HotSpots.GaussianPairing
