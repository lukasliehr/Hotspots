import HotSpots.Foundations.IntervalSurvivalSharp
import HotSpots.Foundations.IntervalExponentialSurvival
import HotSpots.Foundations.IntervalSurvivalRawUniform

/-! All conclusions of the interval survival lemma for the actual mixed heat. -/
noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
open MeasureTheory Set Filter
open scoped NNReal
namespace HotSpots.IntervalPerturbation
open HotSpots.Interval

theorem actual_interval_survival {A a ε : ℝ} (hA : 0 < A) (ha : 0 < a) (hε : 0 ≤ ε)
    (t : ℝ≥0) (ht : 0 < t) :
    (∀ x ∈ Icc 0 A, survivalValue hA (boundedDensity hA a ε) t ht x ∈ Icc 0 1) ∧
    MonotoneOn (survivalValue hA (boundedDensity hA a ε) t ht) (Icc 0 A) ∧
    (∃ g : ℝ → ℝ, ContinuousOn g (Icc 0 A) ∧ g A = 0 ∧
      ∀ x ∈ Icc 0 A,
        HasDerivWithinAt (survivalValue hA (boundedDensity hA a ε) t ht) (g x) (Icc 0 A) x ∧
        0 ≤ g x ∧ g x ≤ 1 / Real.sqrt (2 * (t : ℝ))) ∧
    (∀ x ∈ Icc 0 A, survivalValue hA (boundedDensity hA a ε) t ht x ≤
      Real.exp (a * A / 2 - a ^ 2 * (t : ℝ) / 4)) :=
  ⟨fun _ hx => survivalValue_bounds hA _ t ht hx, survival_monotone hA a ε t ht,
    survival_sharp_derivative hA ha.le hε t ht,
    fun _ hx => survival_exponential_bound hA a ε ha.le hε t ht hx⟩

theorem actual_interval_survival_uniform {A : ℝ} (hA : 0 < A) :
    ∃ ε₀ C : ℝ, 0 < ε₀ ∧ 0 < C ∧ ∀ ε ∈ Icc 0 ε₀,
      ∀ t : ℝ≥0, ∀ ht : 1 ≤ t,
        ‖Real.exp (mixedValue hA 2 ε 0 * (t : ℝ)) •
          mixedHeatContinuous hA (boundedDensity hA 2 ε) t (heatTimePos t ht)
            (FiniteMean.oneL2 (boundedDensity hA 2 ε).measure)‖ ≤ C := by
  obtain ⟨ε₀, C, hε₀, hC, hh⟩ := uniform_survival_raw_bound (a := 2) hA (by norm_num)
  refine ⟨ε₀, C, hε₀, hC, ?_⟩
  intro ε hε t ht
  apply (ContinuousMap.norm_le _ hC.le).mpr
  intro x
  change ‖Real.exp (mixedValue hA 2 ε 0 * (t : ℝ)) *
    survivalValue hA (boundedDensity hA 2 ε) t (heatTimePos t ht) x‖ ≤ C
  rw [Real.norm_of_nonneg (mul_nonneg (Real.exp_pos _).le
    (survivalValue_bounds hA _ t (heatTimePos t ht) x.property).1)]
  exact hh ε hε t ht x x.property

end HotSpots.IntervalPerturbation
