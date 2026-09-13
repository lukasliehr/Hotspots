import HotSpots.Foundations.BoundedGaussianData
import HotSpots.Foundations.GaussianHeatPairing

/-! The explicit Euclidean heat kernel is exactly the density of the
already constructed product Gaussian with variance twice the heat time. -/
noncomputable section
set_option autoImplicit false
open MeasureTheory Set Filter
open scoped Topology NNReal
namespace HotSpots.EuclideanHeat

theorem kernel_eq_productGaussian_density (d : ℕ) {t : ℝ} (ht : 0 < t) (y : Space d) :
    kernel d t y = ProductGaussian.density d (2 * t).toNNReal y := by
  have hv : 0 < (2 * t).toNNReal := by positivity
  rw [GaussianPairing.productGaussian_density_formula d hv, Real.coe_toNNReal _ (by positivity),
    GaussianPairing.inverse_sqrt_pow_eq_exp d (by positivity)]
  rw [show 2 * Real.pi * (2 * t) = 4 * Real.pi * t by ring]
  rw [kernel_eq_radial d ht, Barrel.radialExponential, ← Real.exp_add]
  congr 1
  ring

theorem productGaussian_eq_kernel_measure (d : ℕ) {t : ℝ} (ht : 0 < t) :
    ProductGaussian.probability d (2 * t).toNNReal = (probabilityKernel d t).measure := by
  rw [ProductGaussian.probability_eq_density d (ne_of_gt (by positivity : 0 < (2 * t).toNNReal))]
  unfold Mollification.ProbabilityKernel.measure
  congr 1
  funext y
  rw [probabilityKernel_apply d ht, kernel_eq_productGaussian_density d ht]

theorem productGaussian_setIntegral_kernel {d : ℕ} {S : Set (Space d)}
    (hS : MeasurableSet S) {t : ℝ} (ht : 0 < t) (f : Space d → ℝ) :
    (∫ x in S, f x ∂ProductGaussian.probability d (2 * t).toNNReal) =
      ∫ x in S, kernel d t x * f x := by
  rw [← integral_indicator hS, productGaussian_eq_kernel_measure d ht,
    Mollification.ProbabilityKernel.integral_measure]
  rw [← integral_indicator hS]
  apply integral_congr_ae
  exact Eventually.of_forall fun x => by
    by_cases hx : x ∈ S <;> simp [hx, probabilityKernel_apply d ht, smul_eq_mul]

theorem dataMeasure_at_zero_productGaussian {d : ℕ} {D : Set (Space d)}
    (ho : IsOpen D) {q : Space d → ℝ} (hq : AEStronglyMeasurable q (volume.restrict D))
    (h0 : ∀ᵐ x ∂volume.restrict D, 0 ≤ q x) {t : ℝ} (ht : 0 < t) :
    measureIntegral (dataMeasure D q) t 0 =
      ∫ y in D, q y ∂ProductGaussian.probability d (2 * t).toNNReal := by
  rw [dataMeasure_gaussian_eq hq h0, productGaussian_setIntegral_kernel ho.measurableSet ht]
  apply integral_congr_ae
  exact Eventually.of_forall fun y => by simp only [zero_sub, kernel, norm_neg]

end HotSpots.EuclideanHeat
