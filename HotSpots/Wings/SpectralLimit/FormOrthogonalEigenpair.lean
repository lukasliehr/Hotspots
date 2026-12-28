import HotSpots.Spectrum.Forms.FormEigenspaces
import HotSpots.Wings.SpectralLimit.WeightedProbabilityEigen

/-! A nonsimple actual eigenspace supplies a probability-orthonormal pair by subtracting a scalar projection. -/

noncomputable section
set_option autoImplicit false
open MeasureTheory Set

namespace HotSpots.Variational

variable {V H : Type*}
  [NormedAddCommGroup V] [InnerProductSpace ℝ V] [CompleteSpace V]
  [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]

theorem exists_orthogonal_eigen (J : V →L[ℝ] H) (hi : Function.Injective J)
    {μ : ℝ} {u : V} (hu : IsEigenfunction J μ u)
    (hdim : Module.finrank ℝ (formEigenspace J μ) ≠ 1) :
    ∃ v : V, IsEigenfunction J μ v ∧ inner ℝ (J u) (J v) = 0 := by
  have hu0 : u ≠ 0 := fun hz => hu.1 (by rw [hz, map_zero])
  have huS : u ∈ formEigenspace J μ := (mem_formEigenspace J μ u).mpr hu.2
  have hex : ∃ v ∈ formEigenspace J μ, ∀ c : ℝ, v ≠ c • u := by
    by_contra h
    push Not at h
    have hspan : formEigenspace J μ = Submodule.span ℝ {u} := by
      apply le_antisymm
      · intro v hv
        obtain ⟨c, hc⟩ := h v hv
        exact Submodule.mem_span_singleton.mpr ⟨c, hc.symm⟩
      · exact Submodule.span_le.mpr (singleton_subset_iff.mpr huS)
    exact hdim (by rw [hspan, finrank_span_singleton hu0])
  obtain ⟨v, hv, hvu⟩ := hex
  let c := inner ℝ (J u) (J v) / ‖J u‖ ^ 2
  let q := v - c • u
  have hq : q ∈ formEigenspace J μ := (formEigenspace J μ).sub_mem hv ((formEigenspace J μ).smul_mem c huS)
  have hq0 : J q ≠ 0 := by
    intro hz
    have hzq : q = 0 := hi (hz.trans (map_zero J).symm)
    exact hvu c (sub_eq_zero.mp hzq)
  refine ⟨q, ⟨hq0, (mem_formEigenspace J μ q).mp hq⟩, ?_⟩
  dsimp only [q, c]
  rw [map_sub, map_smul, inner_sub_right, real_inner_smul_right, real_inner_self_eq_norm_sq,
    div_mul_cancel₀ _ (pow_ne_zero 2 (norm_ne_zero_iff.mpr hu.1)), sub_self]

end HotSpots.Variational

namespace HotSpots.WeightedSobolev

variable {d : ℕ} {U : Set (Space d)} (W : Weight U) [IsFiniteMeasure (volume.restrict U)]
  (hU : volume.restrict U ≠ 0)

def probabilityNormalizeEigen (u : graph W) : graph W :=
  Real.sqrt (W.measure.real univ) • normalizeEigen W u

include hU in
theorem probabilityNormalizeEigen_eigen {μ : ℝ} {u : graph W} (hu : IsFormEigenfunction W μ u) :
    IsFormEigenfunction W μ (probabilityNormalizeEigen W u) :=
  form_eigen_smul W (normalizeEigen_eigen W hu)
    (Real.sqrt_pos.mpr (ENNReal.toReal_pos (W.mass_ne_zero hU) W.mass_lt_top.ne)).ne'

theorem probabilityNormalizeEigen_unit {μ : ℝ} {u : graph W} (hu : IsFormEigenfunction W μ u) :
    (∫ z, scalarMap W (probabilityNormalizeEigen W u) z ^ 2 ∂(W.normalize hU).measure) = 1 := by
  have hmass : 0 < W.measure.real univ := ENNReal.toReal_pos (W.mass_ne_zero hU) W.mass_lt_top.ne
  rw [probability_scalar_square, probabilityNormalizeEigen, map_smul, norm_smul, normalizeEigen_norm W hu,
    mul_one, Real.norm_eq_abs, sq_abs, Real.sq_sqrt hmass.le, div_self hmass.ne']

theorem probabilityNormalizeEigen_orthogonal (u v : graph W)
    (huv : inner ℝ (scalarMap W u) (scalarMap W v) = 0) :
    (∫ z, scalarMap W (probabilityNormalizeEigen W u) z * scalarMap W (probabilityNormalizeEigen W v) z
      ∂(W.normalize hU).measure) = 0 := by
  rw [W.integral_normalize, ← scalar_inner_integral]
  simp only [probabilityNormalizeEigen, normalizeEigen, map_smul, real_inner_smul_left, real_inner_smul_right,
    huv, mul_zero, smul_zero]

theorem exists_probability_orthonormal_eigenpair (ho : IsOpen U) {μ : ℝ} {u : graph W}
    (hu : IsFormEigenfunction W μ u)
    (hdim : Module.finrank ℝ (Variational.formEigenspace (scalarMap W) μ) ≠ 1) :
    ∃ F G : graph W, IsFormEigenfunction W μ F ∧ IsFormEigenfunction W μ G ∧
      (∫ z, scalarMap W F z ^ 2 ∂(W.normalize hU).measure) = 1 ∧
      (∫ z, scalarMap W G z ^ 2 ∂(W.normalize hU).measure) = 1 ∧
      (∫ z, scalarMap W F z * scalarMap W G z ∂(W.normalize hU).measure) = 0 := by
  obtain ⟨v, hv, horth⟩ := Variational.exists_orthogonal_eigen (scalarMap W) (scalarMap_injective W ho) hu hdim
  exact ⟨probabilityNormalizeEigen W u, probabilityNormalizeEigen W v,
    probabilityNormalizeEigen_eigen W hU hu, probabilityNormalizeEigen_eigen W hU hv,
    probabilityNormalizeEigen_unit W hU hu, probabilityNormalizeEigen_unit W hU hv,
    probabilityNormalizeEigen_orthogonal W hU u v horth⟩

end HotSpots.WeightedSobolev
