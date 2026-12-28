import HotSpots.Core.Interval.IntervalSimplicity

/-! Each actual interval Neumann or mixed form eigenspace has dimension at most one. -/

noncomputable section
set_option autoImplicit false
open MeasureTheory Set
open scoped ContDiff

namespace HotSpots.Interval

open WeightedSobolev

theorem neumann_eigenspace_finrank_le_one {A : ℝ} (hA : 0 < A) (w : ℝ → ℝ)
    (hw : ContDiffOn ℝ 1 w (Icc 0 A)) (hp : ∀ t ∈ Icc 0 A, 0 < w t) (μ : ℝ) :
    Module.finrank ℝ (Variational.formEigenspace
      (scalarMap (continuousWeight hA w hw.continuousOn hp)) μ) ≤ 1 :=
  Variational.formEigenspace_finrank_le_one _
    (scalarMap_injective _ (domain_open A)) μ (neumann_form_simple hA w hw hp)

def mixedEigenspace {A : ℝ} (hA : 0 < A) (W : Weight (domain A)) (μ : ℝ) :
    Submodule ℝ (mixedSpace hA W) :=
  Variational.formEigenspace (V := mixedSpace hA W) (H := ScalarL2 W)
    (subspaceScalarMap W (mixedSpace hA W)) μ

theorem mixedEigenspace_dimension_of_simple {A : ℝ} (hA : 0 < A)
    (W : Weight (domain A)) (μ : ℝ)
    (hs : ∀ u v : mixedSpace hA W,
      Variational.IsEigenfunction (subspaceScalarMap W (mixedSpace hA W)) μ u →
      Variational.IsEigenfunction (subspaceScalarMap W (mixedSpace hA W)) μ v →
      ∃ r : ℝ, v = r • u) :
    Module.finrank ℝ (mixedEigenspace hA W μ) ≤ 1 :=
  by
    unfold mixedEigenspace
    apply Variational.formEigenspace_finrank_le_one
    · exact subspaceScalarMap_injective W (mixedSpace hA W) (domain_open A)
    · exact hs

theorem mixed_eigenspace_finrank_le_one {A : ℝ} (hA : 0 < A) (w : ℝ → ℝ)
    (hw : ContDiffOn ℝ 1 w (Icc 0 A)) (hp : ∀ t ∈ Icc 0 A, 0 < w t) (μ : ℝ) :
    Module.finrank ℝ (mixedEigenspace hA (continuousWeight hA w hw.continuousOn hp) μ) ≤ 1 :=
  mixedEigenspace_dimension_of_simple hA _ μ (mixed_form_simple (μ := μ) hA w hw hp)

end HotSpots.Interval
