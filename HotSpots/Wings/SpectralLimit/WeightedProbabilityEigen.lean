import HotSpots.Core.SpectralGap.WeightedEigenNormalization
import HotSpots.Core.SpectralGap.WeightedEigenEnergy
import HotSpots.Spectrum.Forms.WeightedEigenfunctionIdentities
import HotSpots.Core.SpectralGap.NormalizedIntegrals

/-! Actual graph moments under probability normalization and normalized eigenfunction identities. -/

noncomputable section
set_option autoImplicit false
open MeasureTheory Set

namespace HotSpots.WeightedSobolev

variable {d : ℕ} {U : Set (Space d)} (W : Weight U) [IsFiniteMeasure (volume.restrict U)]
  (hU : volume.restrict U ≠ 0)

theorem probability_scalar_square (u : graph W) :
    (∫ z, scalarMap W u z ^ 2 ∂(W.normalize hU).measure) = ‖scalarMap W u‖ ^ 2 / W.measure.real univ := by
  rw [W.integral_normalize]
  have hs : (∫ z, scalarMap W u z ^ 2 ∂W.measure) = ‖scalarMap W u‖ ^ 2 := by
    simpa only [pow_two] using (scalar_inner_integral W (scalarMap W u) (scalarMap W u)).symm.trans
      (real_inner_self_eq_norm_mul_norm _)
  rw [hs, smul_eq_mul, div_eq_mul_inv, mul_comm]

theorem probability_gradient_square (u : graph W) :
    (∫ z, ‖gradientMap W u z‖ ^ 2 ∂(W.normalize hU).measure) = energy W u u / W.measure.real univ := by
  rw [W.integral_normalize]
  have hg : (∫ z, ‖gradientMap W u z‖ ^ 2 ∂W.measure) = energy W u u := by
    simp only [energy_integral, real_inner_self_eq_norm_sq]
  rw [hg, smul_eq_mul, div_eq_mul_inv, mul_comm]

theorem probability_eigen_energy {μ : ℝ} {u : graph W} (hu : IsFormEigenfunction W μ u)
    (hunit : (∫ z, scalarMap W u z ^ 2 ∂(W.normalize hU).measure) = 1) :
    (∫ z, ‖gradientMap W u z‖ ^ 2 ∂(W.normalize hU).measure) = μ := by
  rw [probability_scalar_square] at hunit
  rw [probability_gradient_square, form_eigen_energy W hu, mul_div_assoc, hunit, mul_one]

theorem probability_eigen_mean {μ : ℝ} {u : graph W} (hu : IsFormEigenfunction W μ u) (hμ : μ ≠ 0) :
    (∫ z, scalarMap W u z ∂(W.normalize hU).measure) = 0 := by
  have h := ((isEigenfunction_iff W).mpr ⟨u, hu, Filter.EventuallyEq.rfl⟩).integral_eq_zero hμ
  rw [W.integral_normalize, h, smul_zero]

theorem exists_probability_unit_eigen {μ : ℝ} {u : graph W} (hu : IsFormEigenfunction W μ u) :
    ∃ v : graph W, IsFormEigenfunction W μ v ∧
      (∫ z, scalarMap W v z ^ 2 ∂(W.normalize hU).measure) = 1 := by
  have hmass : 0 < W.measure.real univ := ENNReal.toReal_pos (W.mass_ne_zero hU) W.mass_lt_top.ne
  let v := Real.sqrt (W.measure.real univ) • normalizeEigen W u
  refine ⟨v, form_eigen_smul W (normalizeEigen_eigen W hu) (Real.sqrt_pos.mpr hmass).ne', ?_⟩
  rw [probability_scalar_square]
  change ‖scalarMap W (Real.sqrt (W.measure.real univ) • normalizeEigen W u)‖ ^ 2 / W.measure.real univ = 1
  rw [map_smul, norm_smul, normalizeEigen_norm W hu, mul_one, Real.norm_eq_abs, sq_abs,
    Real.sq_sqrt hmass.le, div_self hmass.ne']

end HotSpots.WeightedSobolev
