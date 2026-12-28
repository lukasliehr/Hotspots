import HotSpots.Core.ProductMixing.GaussianHeatPairing

/-! The exact restricted integral against the product Gaussian density. -/
noncomputable section
set_option autoImplicit false
open MeasureTheory Set
open scoped NNReal
namespace HotSpots.ProductGaussian

theorem setIntegral_density {n : ℕ} {v : ℝ≥0} (hv : v ≠ 0)
    {A : Set (Space n)} (hA : MeasurableSet A) (f : Space n → ℝ) :
    (∫ y in A, f y ∂probability n v) = ∫ y in A, density n v y * f y := by
  rw [probability_eq_density n hv]
  rw [setIntegral_withDensity_eq_setIntegral_toReal_smul
    (density_continuous n v).measurable.ennreal_ofReal
    (Filter.Eventually.of_forall fun _ => ENNReal.ofReal_lt_top) f hA]
  apply integral_congr_ae
  filter_upwards [] with y
  have hd : 0 ≤ density n v y := piDensity_nonneg n v (WithLp.ofLp y)
  simp only [ENNReal.toReal_ofReal hd, smul_eq_mul]

end HotSpots.ProductGaussian
