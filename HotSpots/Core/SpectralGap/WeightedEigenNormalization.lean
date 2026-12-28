import HotSpots.Spectrum.Forms.FormEigenspaces
import HotSpots.Spectrum.Forms.WeightedEigenfunctionBridge

/-! Positive scalar normalization of actual weighted form eigenfunctions. -/

noncomputable section
set_option autoImplicit false
open MeasureTheory Set

namespace HotSpots.WeightedSobolev

variable {d : ℕ} {K : Set (Space d)} (W : Weight K)

def normalizeEigen (u : graph W) : graph W := ‖scalarMap W u‖⁻¹ • u

theorem form_eigen_smul {μ c : ℝ} {u : graph W} (hu : IsFormEigenfunction W μ u) (hc : c ≠ 0) :
    IsFormEigenfunction W μ (c • u) := by
  refine ⟨?_, (Variational.mem_formEigenspace (scalarMap W) μ (c • u)).mp ?_⟩
  · rw [map_smul]
    exact smul_ne_zero hc hu.1
  · exact (Variational.formEigenspace (scalarMap W) μ).smul_mem c
      ((Variational.mem_formEigenspace (scalarMap W) μ u).mpr hu.2)

theorem normalizeEigen_eigen {μ : ℝ} {u : graph W} (hu : IsFormEigenfunction W μ u) :
    IsFormEigenfunction W μ (normalizeEigen W u) :=
  form_eigen_smul W hu (inv_ne_zero (norm_ne_zero_iff.mpr hu.1))

theorem normalizeEigen_norm {μ : ℝ} {u : graph W} (hu : IsFormEigenfunction W μ u) :
    ‖scalarMap W (normalizeEigen W u)‖ = 1 := by
  rw [normalizeEigen, map_smul, norm_smul, Real.norm_eq_abs,
    abs_of_pos (inv_pos.mpr (norm_pos_iff.mpr hu.1)), inv_mul_cancel₀ (norm_ne_zero_iff.mpr hu.1)]

theorem scalar_normalizeEigen_ae (u : graph W) :
    scalarMap W (normalizeEigen W u) =ᵐ[volume.restrict K]
      fun z => ‖scalarMap W u‖⁻¹ * scalarMap W u z := by
  apply W.ae_iff.mp
  rw [normalizeEigen, map_smul]
  filter_upwards [Lp.coeFn_smul ‖scalarMap W u‖⁻¹ (scalarMap W u)] with z hz
  exact hz

theorem normalizeEigen_odd (T : graph W →L[ℝ] graph W) {u : graph W} (hu : T u = -u) :
    T (normalizeEigen W u) = -normalizeEigen W u := by
  simp only [normalizeEigen, map_smul, hu, smul_neg]

end HotSpots.WeightedSobolev
