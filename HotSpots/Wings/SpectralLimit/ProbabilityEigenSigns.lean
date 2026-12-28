import HotSpots.Wings.SpectralLimit.FormOrthogonalEigenpair

/-! Positive probability normalization preserves actual scalar signs and linear parity. -/

noncomputable section
set_option autoImplicit false
open MeasureTheory Set Filter

namespace HotSpots.WeightedSobolev

variable {d : ℕ} {U : Set (Space d)} (W : Weight U) [IsFiniteMeasure (volume.restrict U)]
  (hU : volume.restrict U ≠ 0)

omit [IsFiniteMeasure (volume.restrict U)] in
theorem probabilityNormalizeEigen_scalar (u : graph W) :
    scalarMap W (probabilityNormalizeEigen W u) =ᵐ[volume.restrict U]
      (fun z => Real.sqrt (W.measure.real univ) * (‖scalarMap W u‖⁻¹ * scalarMap W u z)) := by
  rw [probabilityNormalizeEigen, map_smul]
  have hs := W.ae_iff.mp (Lp.coeFn_smul (Real.sqrt (W.measure.real univ)) (scalarMap W (normalizeEigen W u)))
  filter_upwards [hs, scalar_normalizeEigen_ae W u] with z hz hn
  exact hz.trans (congrArg (fun r : ℝ => Real.sqrt (W.measure.real univ) * r) hn)

include hU in
theorem probabilityNormalizeEigen_positive {μ : ℝ} {u : graph W} (hu : IsFormEigenfunction W μ u)
    {P : Set (Space d)} (hPU : P ⊆ U) (hp : ∀ᵐ z ∂volume.restrict P, 0 < scalarMap W u z) :
    ∀ᵐ z ∂volume.restrict P, 0 < scalarMap W (probabilityNormalizeEigen W u) z := by
  have hmass : 0 < W.measure.real univ := ENNReal.toReal_pos (W.mass_ne_zero hU) W.mass_lt_top.ne
  filter_upwards [ae_restrict_of_ae_restrict_of_subset hPU (probabilityNormalizeEigen_scalar W u), hp] with z hz hpz
  rw [hz]
  exact mul_pos (Real.sqrt_pos.mpr hmass) (mul_pos (inv_pos.mpr (norm_pos_iff.mpr hu.1)) hpz)

include hU in
theorem probabilityNormalizeEigen_negative {μ : ℝ} {u : graph W} (hu : IsFormEigenfunction W μ u)
    {P : Set (Space d)} (hPU : P ⊆ U) (hp : ∀ᵐ z ∂volume.restrict P, scalarMap W u z < 0) :
    ∀ᵐ z ∂volume.restrict P, scalarMap W (probabilityNormalizeEigen W u) z < 0 := by
  have hmass : 0 < W.measure.real univ := ENNReal.toReal_pos (W.mass_ne_zero hU) W.mass_lt_top.ne
  filter_upwards [ae_restrict_of_ae_restrict_of_subset hPU (probabilityNormalizeEigen_scalar W u), hp] with z hz hpz
  rw [hz]
  exact mul_neg_of_pos_of_neg (Real.sqrt_pos.mpr hmass) (mul_neg_of_pos_of_neg (inv_pos.mpr (norm_pos_iff.mpr hu.1)) hpz)

omit [IsFiniteMeasure (volume.restrict U)] in
theorem probabilityNormalizeEigen_odd (R : graph W →L[ℝ] graph W) {u : graph W} (hu : R u = -u) :
    R (probabilityNormalizeEigen W u) = -probabilityNormalizeEigen W u := by
  simp only [probabilityNormalizeEigen, normalizeEigen, map_smul, hu, smul_neg]

end HotSpots.WeightedSobolev
