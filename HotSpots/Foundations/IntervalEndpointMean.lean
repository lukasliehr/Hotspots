import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.MeasureTheory.Integral.Bochner.Basic
import Mathlib.Topology.MetricSpace.Lipschitz

/-! A nonnegative Lipschitz function's endpoint value is controlled by its weighted mean. -/
noncomputable section
set_option autoImplicit false
open MeasureTheory Set Metric
open scoped NNReal
namespace HotSpots.Interval

theorem endpoint_le_weighted_mean {A η m : ℝ} (μ : Measure ℝ) [IsFiniteMeasure μ]
    {f : ℝ → ℝ} (hf : Integrable f μ) (hf0 : ∀ᵐ x ∂μ, 0 ≤ f x)
    {L : ℝ≥0} (hL : LipschitzOnWith L f (Icc 0 A))
    (hη : 0 < η) (hηA : η ≤ A) (hm : 0 < m)
    (hmass : m * η ≤ μ.real (Icc (A - η) A)) :
    f A ≤ (∫ x, f x ∂μ) / (m * η) + (L : ℝ) * η := by
  have hden : 0 < m * η := mul_pos hm hη
  have hmean := integral_nonneg_of_ae hf0
  let d := f A - (L : ℝ) * η
  by_cases hd : d ≤ 0
  · have hdiv := div_nonneg hmean hden.le
    dsimp only [d] at hd
    linarith
  · have hd0 : 0 < d := lt_of_not_ge hd
    have hpoint : ∀ᵐ x ∂μ, (Icc (A - η) A).indicator (fun _ => d) x ≤ f x := by
      filter_upwards [hf0] with x hx0
      by_cases hx : x ∈ Icc (A - η) A
      · rw [indicator_of_mem hx]
        have hx' : x ∈ Icc 0 A := ⟨by linarith [hx.1], hx.2⟩
        have hA' : A ∈ Icc (0 : ℝ) A := ⟨hη.le.trans hηA, le_rfl⟩
        have hh := hL.dist_le_mul A hA' x hx'
        rw [Real.dist_eq, Real.dist_eq, abs_of_nonneg (sub_nonneg.mpr hx.2)] at hh
        have hdist : A - x ≤ η := by linarith [hx.1]
        have hle := (le_abs_self (f A - f x)).trans hh
        have hm := mul_le_mul_of_nonneg_left hdist L.coe_nonneg
        dsimp only [d]
        linarith
      · rw [indicator_of_notMem hx]
        exact hx0
    have hi := integral_mono_ae ((integrable_const d).indicator measurableSet_Icc) hf hpoint
    rw [integral_indicator measurableSet_Icc, integral_const, smul_eq_mul] at hi
    have hi' : μ.real (Icc (A - η) A) * d ≤ ∫ x, f x ∂μ := by
      simpa only [measureReal_def, Measure.restrict_apply_univ] using hi
    have hm' := mul_le_mul_of_nonneg_right hmass hd0.le
    have hbound : d ≤ (∫ x, f x ∂μ) / (m * η) :=
      (le_div_iff₀ hden).mpr (by simpa only [mul_comm] using hm'.trans hi')
    dsimp only [d] at hbound
    linarith

end HotSpots.Interval
