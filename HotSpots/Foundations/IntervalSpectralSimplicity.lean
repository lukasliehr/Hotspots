import HotSpots.Foundations.IntervalSpectralRealization

/-! Every eigenvalue in either constructed C1 weighted interval spectrum has
an eigenspace of dimension exactly one. -/

noncomputable section
set_option autoImplicit false
open MeasureTheory Set
open scoped ContDiff

namespace HotSpots.Interval

open WeightedSobolev

theorem mixed_eigenspace_finrank_eq_one {A : ℝ} (hA : 0 < A) (w : ℝ → ℝ)
    (hw : ContDiffOn ℝ 1 w (Icc 0 A)) (hp : ∀ t ∈ Icc 0 A, 0 < w t) (n : ℕ) :
    Module.finrank ℝ (mixedEigenspace hA (continuousWeight hA w hw.continuousOn hp)
      (mixedValue hA (continuousWeight hA w hw.continuousOn hp) n)) = 1 := by
  unfold mixedEigenspace
  apply Variational.formEigenspace_finrank_eq_one
  · exact subspaceScalarMap_injective _ _ (domain_open A)
  · exact mixed_inclusion_compact hA _
  · exact mixed_form_simple hA w hw hp
  · exact ⟨mixedVector hA _ n, mixedVector_eigen hA _ n⟩

theorem neumann_eigenspace_finrank_eq_one {A : ℝ} (hA : 0 < A) (w : ℝ → ℝ)
    (hw : ContDiffOn ℝ 1 w (Icc 0 A)) (hp : ∀ t ∈ Icc 0 A, 0 < w t) (n : ℕ) :
    Module.finrank ℝ (Variational.formEigenspace
      (scalarMap (continuousWeight hA w hw.continuousOn hp))
      (Variational.formValue (scalarMap (continuousWeight hA w hw.continuousOn hp))
        (neumannSpectrum hA (continuousWeight hA w hw.continuousOn hp)) n)) = 1 := by
  apply Variational.formEigenspace_finrank_eq_one
  · exact scalarMap_injective _ (domain_open A)
  · exact weighted_inclusion_compact _
  · exact neumann_form_simple hA w hw hp
  · exact ⟨Variational.formVector _ (neumannSpectrum hA _) n, Variational.formVector_eigen _ _ n⟩

end HotSpots.Interval
