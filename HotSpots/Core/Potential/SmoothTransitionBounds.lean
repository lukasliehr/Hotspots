import HotSpots.Sobolev.Cylinder.AxialCutoff
import Mathlib.Analysis.Calculus.Deriv.Support

/-! The actual smooth transition has compactly supported first and second derivatives. -/

noncomputable section
set_option autoImplicit false
open Set Filter Metric
open scoped Topology ContDiff NNReal

namespace HotSpots.SmoothTransition

theorem first_contDiff : ContDiff ℝ ∞ (deriv Real.smoothTransition) :=
  (contDiff_infty_iff_deriv.mp (Real.smoothTransition.contDiff : ContDiff ℝ ∞ Real.smoothTransition)).2

theorem first_support : Function.support (deriv Real.smoothTransition) ⊆ Icc 0 1 := by
  intro x hx
  change deriv Real.smoothTransition x ≠ 0 at hx
  by_cases hx0 : 0 ≤ x
  · by_cases hx1 : x ≤ 1
    · exact ⟨hx0, hx1⟩
    · exfalso
      apply hx
      have he : Real.smoothTransition =ᶠ[𝓝 x] (fun _ => (1 : ℝ)) :=
        Filter.Eventually.mono (Ioi_mem_nhds (lt_of_not_ge hx1))
          fun y hy => Real.smoothTransition.one_of_one_le hy.le
      simpa only [deriv_const] using he.deriv_eq
  · exfalso
    apply hx
    have he : Real.smoothTransition =ᶠ[𝓝 x] (fun _ => (0 : ℝ)) :=
      Filter.Eventually.mono (Iio_mem_nhds (lt_of_not_ge hx0))
        fun y hy => Real.smoothTransition.zero_of_nonpos hy.le
    simpa only [deriv_const] using he.deriv_eq

theorem first_compactSupport : HasCompactSupport (deriv Real.smoothTransition) :=
  isCompact_Icc.of_isClosed_subset (isClosed_tsupport _) (closure_minimal first_support isClosed_Icc)

theorem second_compactSupport : HasCompactSupport (deriv (deriv Real.smoothTransition)) :=
  first_compactSupport.deriv

theorem derivative_bounds : ∃ C₁ C₂ : ℝ≥0,
    (∀ x, ‖deriv Real.smoothTransition x‖ ≤ (C₁ : ℝ)) ∧
      (∀ x, ‖deriv (deriv Real.smoothTransition) x‖ ≤ (C₂ : ℝ)) := by
  obtain ⟨M₁, hM₁⟩ := first_compactSupport.exists_bound_of_continuous first_contDiff.continuous
  obtain ⟨M₂, hM₂⟩ := second_compactSupport.exists_bound_of_continuous
    (first_contDiff.continuous_deriv (by simp))
  exact ⟨⟨max M₁ 0, le_max_right _ _⟩, ⟨max M₂ 0, le_max_right _ _⟩,
    fun x => (hM₁ x).trans (le_max_left _ _), fun x => (hM₂ x).trans (le_max_left _ _)⟩

theorem lipschitz_and_derivative_lipschitz : ∃ C₁ C₂ : ℝ≥0,
    LipschitzWith C₁ Real.smoothTransition ∧ LipschitzWith C₂ (deriv Real.smoothTransition) := by
  obtain ⟨C₁, C₂, h₁, h₂⟩ := derivative_bounds
  refine ⟨C₁, C₂, ?_, ?_⟩
  · exact lipschitzWith_of_nnnorm_deriv_le
      ((Real.smoothTransition.contDiff : ContDiff ℝ 1 Real.smoothTransition).differentiable one_ne_zero)
      (fun x => by exact_mod_cast h₁ x)
  · exact lipschitzWith_of_nnnorm_deriv_le (first_contDiff.differentiable (by simp))
      (fun x => by exact_mod_cast h₂ x)

end HotSpots.SmoothTransition
