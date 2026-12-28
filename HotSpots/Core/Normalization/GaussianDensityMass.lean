import HotSpots.Core.Normalization.GaussianDensityL2
import HotSpots.Core.Normalization.L2PositivePairing

/-! The positive Gaussian L2 test has exactly the restricted Gaussian mass, at most one. -/
noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
open MeasureTheory Set Filter Metric
open scoped NNReal
namespace HotSpots.GaussianPairing
open WeightedSobolev

local instance ouWeight_probability {n : ℕ} (hn : 0 < n) :
    IsProbabilityMeasure (GaussianBall.ouWeight hn).measure :=
  GaussianBall.weight_isProbability n hn (GaussianBall.radius_pos hn)

theorem densityL2_inner_one {n : ℕ} (hn : 0 < n) {v : ℝ≥0} (hv : 0 < v) :
    inner ℝ (densityL2 hn v) (FiniteMean.oneL2 (GaussianBall.ouWeight hn).measure) =
      (ProductGaussian.probability n v).real (GaussianBall.ouDomain n) := by
  rw [densityL2_inner hn hv]
  calc
    _ = ∫ y in GaussianBall.ouDomain n, ProductGaussian.density n v y := by
      apply integral_congr_ae
      filter_upwards [(GaussianBall.ouWeight hn).ae_iff.mp
        (FiniteMean.oneL2_ae (GaussianBall.ouWeight hn).measure)] with y hy
      rw [hy, mul_one]
    _ = _ := (productGaussian_real_eq_setIntegral hv.ne' (GaussianBall.ouDomain_open n).measurableSet).symm

theorem densityL2_mass_bounds {n : ℕ} (hn : 0 < n) {v : ℝ≥0} (hv : 0 < v) :
    inner ℝ (densityL2 hn v) (FiniteMean.oneL2 (GaussianBall.ouWeight hn).measure) ∈ Icc 0 1 := by
  rw [densityL2_inner_one hn hv]
  exact ⟨measureReal_nonneg, measureReal_le_one⟩

theorem densityL2_inner_le {n : ℕ} (hn : 0 < n) {v : ℝ≥0} (hv : 0 < v)
    (f : ScalarL2 (GaussianBall.ouWeight hn)) {M : ℝ} (hM : 0 ≤ M)
    (hf : ∀ᵐ y ∂(GaussianBall.ouWeight hn).measure, f y ≤ M) : inner ℝ (densityL2 hn v) f ≤ M :=
  (OrderL2.inner_le_constant _ f (densityL2_nonneg hn v) hf).trans
    ((mul_le_mul_of_nonneg_left (densityL2_mass_bounds hn hv).2 hM).trans_eq (mul_one _))

end HotSpots.GaussianPairing
