import HotSpots.Spectrum.Forms.MeanZeroRayleigh
import HotSpots.Core.SpectralGap.WeightedGraphMean
import HotSpots.Core.Interval.SpectralVariance

/-! The general equality criterion on the actual weighted weak graph, with
its probability mean and its constant function. -/

noncomputable section
set_option autoImplicit false
open MeasureTheory Set

namespace HotSpots.WeightedSobolev

variable {d : ℕ} {K : Set (Space d)} (W : Weight K)

def energyBilinear : graph W →ₗ[ℝ] graph W →ₗ[ℝ] ℝ :=
  (innerₗ (VectorL2 W)).compl₁₂ (gradientMap W).toLinearMap (gradientMap W).toLinearMap

theorem energyBilinear_apply (u v : graph W) : energyBilinear W u v = energy W u v := rfl

variable [IsFiniteMeasure (volume.restrict K)] [IsProbabilityMeasure W.measure]

theorem mean_constantOne : meanMap W (constantOne W) = 1 := by
  rw [meanMap_probability, constantOne_scalar]
  calc
    _ = ∫ _x : Space d, (1 : ℝ) ∂W.measure := integral_congr_ae (FiniteMean.oneL2_ae _)
    _ = 1 := by simp

theorem scalar_inner_constantOne (u : graph W) :
    inner ℝ (scalarMap W u) (scalarMap W (constantOne W)) = meanMap W u := by
  rw [constantOne_scalar, FiniteMean.inner_oneL2, meanMap_probability]

theorem form_eigen_of_mean_zero_rayleigh_equality (μ : ℝ) (f : graph W)
    (hmin : ∀ v : graph W, meanMap W v = 0 → μ * ‖scalarMap W v‖ ^ 2 ≤ energy W v v)
    (hmf : meanMap W f = 0) (hunit : ‖scalarMap W f‖ = 1)
    (heq : energy W f f = μ) : IsFormEigenfunction W μ f := by
  refine ⟨?_, ?_⟩
  · intro hz
    simp only [hz, norm_zero] at hunit
    exact zero_ne_one hunit
  · simp only [variational_energy]
    exact Variational.rayleigh_equality_all_tests (energyBilinear W)
      (scalarMap W).toLinearMap (meanMap W).toLinearMap (constantOne W)
      (mean_constantOne W) (scalar_inner_constantOne W)
      (fun u v => by
        change inner ℝ (gradientMap W u) (gradientMap W v) =
          inner ℝ (gradientMap W v) (gradientMap W u)
        exact real_inner_comm _ _)
      (fun u => by
        change inner ℝ (gradientMap W u) (gradientMap W (constantOne W)) = 0
        rw [constantOne_gradient, inner_zero_right])
      μ f hmin hmf (by
        change energy W f f = μ * ‖scalarMap W f‖ ^ 2
        simpa only [hunit, one_pow, mul_one] using heq)

end HotSpots.WeightedSobolev
