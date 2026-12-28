import HotSpots.Core.Interval.IntervalFluxCurvature
import HotSpots.Core.Interval.IntervalSpectralRealization

/-! A C2 potential gives the curvature lower bound for the constructed
Neumann interval spectrum. Derivatives at endpoints are within derivatives. -/

noncomputable section
set_option autoImplicit false
open MeasureTheory Set

namespace HotSpots.IntervalCurvature

open WeightedSobolev

def potentialWeight {A : ℝ} (hA : 0 < A) (U : ℝ → ℝ)
    (hU : ContDiffOn ℝ 2 U (Icc 0 A)) : Weight (Interval.domain A) :=
  Interval.continuousWeight hA (fun x => Real.exp (-U x)) hU.neg.exp.continuousOn
    (fun x _ => Real.exp_pos (-U x))

theorem potentialWeight_integral {A : ℝ} (hA : 0 < A) (U : ℝ → ℝ)
    (hU : ContDiffOn ℝ 2 U (Icc 0 A)) (F : Space 1 → ℝ) :
    (∫ x, F x ∂(potentialWeight hA U hU).measure) =
      ∫ t in Ioo 0 A, Real.exp (-U t) * F (RealLine.point t) :=
  Interval.continuousWeight_integral_ambient hA _ hU.neg.exp.continuousOn _ F

theorem potential_eigenvalue_lower_bound {A μ ρ : ℝ} (hA : 0 < A) (U : ℝ → ℝ)
    (hU : ContDiffOn ℝ 2 U (Icc 0 A))
    (hρ : ∀ x ∈ Icc 0 A, ρ ≤ derivWithin (derivWithin U (Icc 0 A)) (Icc 0 A) x)
    (hμ : 0 < μ) (u : graph (potentialWeight hA U hU))
    (hu : Variational.IsEigenfunction (scalarMap (potentialWeight hA U hU)) μ u) : ρ ≤ μ := by
  let w : ℝ → ℝ := fun x => Real.exp (-U x)
  have hU₁ : ContDiffOn ℝ 1 U (Icc 0 A) := hU.of_le (by norm_num)
  have hw : ContDiffOn ℝ 1 w (Icc 0 A) := hU₁.neg.exp
  have hwp : ∀ x ∈ Icc 0 A, 0 < w x := fun x _ => Real.exp_pos _
  obtain ⟨c, hc0, hcA⟩ := Interval.neumann_form_classical_regularity hA w hw hwp u hu
  have hp : ContDiffOn ℝ 1 (derivWithin U (Icc 0 A)) (Icc 0 A) :=
    ((contDiffOn_succ_iff_derivWithin (uniqueDiffOn_Icc hA)).mp hU).2.2
  have hp' : ContinuousOn (derivWithin (derivWithin U (Icc 0 A)) (Icc 0 A)) (Icc 0 A) :=
    ((contDiffOn_succ_iff_derivWithin (n := 0) (uniqueDiffOn_Icc hA)).mp hp).2.2.continuousOn
  apply c.curvature_lower_bound hA hw.continuousOn hwp hp.continuousOn hp' _ _ hρ hc0 hcA hμ
    (Interval.representative_nonzero _ u hu.1 c.value_ae)
  · intro x hx
    convert! (((hU₁.differentiableOn (by norm_num)) x hx).hasDerivWithinAt.neg.exp) using 1
    simp only [Pi.neg_apply]
    ring
  · intro x hx
    exact ((hp.differentiableOn (by norm_num)) x hx).hasDerivWithinAt

theorem potential_first_value_lower_bound {A ρ : ℝ} (hA : 0 < A) (U : ℝ → ℝ)
    (hU : ContDiffOn ℝ 2 U (Icc 0 A))
    (hρ : ∀ x ∈ Icc 0 A, ρ ≤ derivWithin (derivWithin U (Icc 0 A)) (Icc 0 A) x) :
    ρ ≤ Variational.formValue (scalarMap (potentialWeight hA U hU))
      (Interval.neumannSpectrum hA (potentialWeight hA U hU)) 1 := by
  exact potential_eigenvalue_lower_bound hA U hU hρ (Interval.neumann_first_positive hA _)
    (Variational.formVector _ (Interval.neumannSpectrum hA _) 1) (Variational.formVector_eigen _ _ 1)

end HotSpots.IntervalCurvature
