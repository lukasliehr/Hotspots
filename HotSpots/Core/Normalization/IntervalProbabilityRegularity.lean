import HotSpots.Core.Normalization.IntervalProbabilityEndpoint

/-! Continuous closed-interval data are integrable for the actual interval probability measure. -/
noncomputable section
set_option autoImplicit false
open MeasureTheory Set Filter
namespace HotSpots.IntervalPerturbation

theorem realProbability_ae_mem {A : ℝ} (hA : 0 < A) (a ε : ℝ) :
    ∀ᵐ x ∂realProbability hA a ε, x ∈ Ioo 0 A := by
  exact (ae_map_iff (μ := (probabilityWeight hA a ε).measure) (p := fun x : ℝ => x ∈ Ioo 0 A)
    RealLine.coordinate.continuous.aemeasurable measurableSet_Ioo).mpr
      ((probabilityWeight hA a ε).ae_iff.mpr (ae_restrict_mem (Interval.domain_open A).measurableSet))

theorem realProbability_integrable {A : ℝ} (hA : 0 < A) (a ε : ℝ) {f : ℝ → ℝ}
    (hf : ContinuousOn f (Icc 0 A)) : Integrable f (realProbability hA a ε) := by
  have he : (realProbability hA a ε).restrict (Icc 0 A) = realProbability hA a ε := by
    apply Measure.restrict_eq_self_of_ae_mem
    exact (realProbability_ae_mem hA a ε).mono fun _ hx => Ioo_subset_Icc_self hx
  rw [← he]
  exact hf.integrableOn_compact isCompact_Icc

theorem realProbability_nonneg {A : ℝ} (hA : 0 < A) (a ε : ℝ) {f : ℝ → ℝ}
    (hf : ∀ x ∈ Icc 0 A, 0 ≤ f x) : ∀ᵐ x ∂realProbability hA a ε, 0 ≤ f x :=
  (realProbability_ae_mem hA a ε).mono fun x hx => hf x (Ioo_subset_Icc_self hx)

end HotSpots.IntervalPerturbation
