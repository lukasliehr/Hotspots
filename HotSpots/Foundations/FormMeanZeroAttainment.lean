import HotSpots.Foundations.FormRayleighEquality
import HotSpots.Foundations.FormEigenspaces

/-! Equality below the first mean-zero spectral level, and algebraic
mean correction in the actual weak graph. -/
noncomputable section
set_option autoImplicit false
open MeasureTheory Set

namespace HotSpots.WeightedSobolev
variable {d : ℕ} {D : Set (Space d)} (W : Weight D)
  [IsFiniteMeasure (volume.restrict D)]

variable (ho : IsOpen D) (hc : IsPreconnected D)
  (s : CompactSpectrum.OrderedData (Variational.resolvent (scalarMap W)))
  (hz : Variational.formValue (scalarMap W) s 0 = 0)

include ho hc hz in
theorem first_subcritical_attainment (μ : ℝ)
    (hμ : μ ≤ Variational.formValue (scalarMap W) s 1) {u : graph W}
    (hm : (∫ x, scalarMap W u x ∂W.measure) = 0)
    (he : energy W u u = μ * ‖scalarMap W u‖ ^ 2) :
    u ∈ Variational.formEigenspace (scalarMap W) μ := by
  by_cases hu : scalarMap W u = 0
  · have hue : u = 0 := scalarMap_injective W ho (hu.trans (map_zero _).symm)
    rw [hue]
    exact (Variational.formEigenspace (scalarMap W) μ).zero_mem
  · have hN := first_energy_of_integral_zero W ho hc s hz u hm
    have hnorm : 0 < ‖scalarMap W u‖ ^ 2 := sq_pos_of_pos (norm_pos_iff.mpr hu)
    have hval : μ = Variational.formValue (scalarMap W) s 1 := by
      apply le_antisymm hμ
      rw [he] at hN
      nlinarith
    have he' : energy W u u = Variational.formValue (scalarMap W) s 1 * ‖scalarMap W u‖ ^ 2 :=
      hval ▸ he
    have huE := first_rayleigh_equality_eigen W ho hc s hz hu hm he'
    rw [hval]
    exact (Variational.mem_formEigenspace _ _ _).mpr huE.2

def meanCorrect (w f : graph W) : graph W :=
  f - ((∫ x, scalarMap W f x ∂W.measure) / (∫ x, scalarMap W w x ∂W.measure)) • w

theorem meanCorrect_integral_zero {w : graph W}
    (hw : (∫ x, scalarMap W w x ∂W.measure) ≠ 0) (f : graph W) :
    (∫ x, scalarMap W (meanCorrect W w f) x ∂W.measure) = 0 := by
  rw [← FiniteMean.inner_oneL2, meanCorrect, map_sub, map_smul,
    inner_sub_left, real_inner_smul_left, FiniteMean.inner_oneL2,
    FiniteMean.inner_oneL2, div_mul_cancel₀ _ hw, sub_self]

end HotSpots.WeightedSobolev
