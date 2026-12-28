import HotSpots.Core.Potential.CoreParameterC11

/-! Finite supremum constants for the compactly supported detector and the actual cutoff. -/

noncomputable section
set_option autoImplicit false
open Set
open scoped ContDiff NNReal

namespace HotSpots

namespace DerivativeSupremum

variable {E F : Type*} [Nonempty E] [NormedAddCommGroup F]

def normSup (f : E → F) : ℝ≥0 :=
  ⟨max (sSup (range fun x => ‖f x‖)) 0, le_max_right _ _⟩

omit [Nonempty E] in
theorem range_bddAbove {f : E → F} (hb : ∃ C : ℝ, ∀ x, ‖f x‖ ≤ C) :
    BddAbove (range fun x => ‖f x‖) := by
  obtain ⟨C, hC⟩ := hb
  refine ⟨C, ?_⟩
  rintro _ ⟨x, rfl⟩
  exact hC x

omit [Nonempty E] in
theorem norm_le_normSup {f : E → F} (hb : ∃ C : ℝ, ∀ x, ‖f x‖ ≤ C) (x : E) :
    ‖f x‖ ≤ (normSup f : ℝ) :=
  (le_csSup (range_bddAbove hb) (mem_range_self x)).trans (le_max_left _ _)

theorem normSup_eq_sSup {f : E → F} (hb : ∃ C : ℝ, ∀ x, ‖f x‖ ≤ C) :
    (normSup f : ℝ) = sSup (range fun x => ‖f x‖) := by
  let x : E := Classical.choice inferInstance
  exact max_eq_left ((norm_nonneg (f x)).trans
    (le_csSup (range_bddAbove hb) (mem_range_self x)))

end DerivativeSupremum

namespace CoreParameter

theorem detector_derivative_bounds {ψ : ℝ → ℝ} (hψ : ContDiff ℝ ∞ ψ)
    (hc : HasCompactSupport ψ) : ∃ L M : ℝ≥0,
    (∀ r, |deriv ψ r| ≤ (L : ℝ)) ∧ (∀ r, |deriv (deriv ψ) r| ≤ (M : ℝ)) := by
  have h₁ : ContDiff ℝ ∞ (deriv ψ) := (contDiff_infty_iff_deriv.mp hψ).2
  obtain ⟨L, hL⟩ := hc.deriv.exists_bound_of_continuous h₁.continuous
  obtain ⟨M, hM⟩ := hc.deriv.deriv.exists_bound_of_continuous
    ((contDiff_infty_iff_deriv.mp h₁).2.continuous)
  exact ⟨⟨max L 0, le_max_right _ _⟩, ⟨max M 0, le_max_right _ _⟩,
    fun r => (hL r).trans (le_max_left _ _), fun r => (hM r).trans (le_max_left _ _)⟩

def detectorFirst (ψ : ℝ → ℝ) : ℝ≥0 := DerivativeSupremum.normSup (deriv ψ)
def detectorSecond (ψ : ℝ → ℝ) : ℝ≥0 := DerivativeSupremum.normSup (deriv (deriv ψ))
def cutoffFirst (β d : ℝ) : ℝ≥0 := DerivativeSupremum.normSup (fderiv ℝ (CoreCutoff.theta β d))
def cutoffSecond (β d : ℝ) : ℝ≥0 :=
  DerivativeSupremum.normSup (fderiv ℝ (fderiv ℝ (CoreCutoff.theta β d)))

theorem supremum_bounds {ψ : ℝ → ℝ} (hψ : ContDiff ℝ ∞ ψ)
    (hc : HasCompactSupport ψ) (β d : ℝ) :
    (∀ r, |deriv ψ r| ≤ (detectorFirst ψ : ℝ)) ∧
    (∀ r, |deriv (deriv ψ) r| ≤ (detectorSecond ψ : ℝ)) ∧
    (∀ p, ‖fderiv ℝ (CoreCutoff.theta β d) p‖ ≤ (cutoffFirst β d : ℝ)) ∧
    (∀ p, ‖fderiv ℝ (fderiv ℝ (CoreCutoff.theta β d)) p‖ ≤ (cutoffSecond β d : ℝ)) := by
  obtain ⟨L, M, hL, hM⟩ := detector_derivative_bounds hψ hc
  obtain ⟨C, D, hC, hD⟩ := CoreCutoff.derivative_bounds β d
  exact ⟨DerivativeSupremum.norm_le_normSup (f := deriv ψ) ⟨L, hL⟩,
    DerivativeSupremum.norm_le_normSup (f := deriv (deriv ψ)) ⟨M, hM⟩,
    DerivativeSupremum.norm_le_normSup (f := fderiv ℝ (CoreCutoff.theta β d)) ⟨C, hC⟩,
    DerivativeSupremum.norm_le_normSup
      (f := fderiv ℝ (fderiv ℝ (CoreCutoff.theta β d))) ⟨D, hD⟩⟩

theorem suprema_eq {ψ : ℝ → ℝ} (hψ : ContDiff ℝ ∞ ψ)
    (hc : HasCompactSupport ψ) (β d : ℝ) :
    (detectorFirst ψ : ℝ) = sSup (range fun r => |deriv ψ r|) ∧
    (detectorSecond ψ : ℝ) = sSup (range fun r => |deriv (deriv ψ) r|) ∧
    (cutoffFirst β d : ℝ) = sSup (range fun p => ‖gradient (CoreCutoff.theta β d) p‖) ∧
    (cutoffSecond β d : ℝ) = sSup (range fun p => ‖fderiv ℝ (fderiv ℝ (CoreCutoff.theta β d)) p‖) := by
  obtain ⟨L, M, hL, hM⟩ := detector_derivative_bounds hψ hc
  obtain ⟨C, D, hC, hD⟩ := CoreCutoff.derivative_bounds β d
  refine ⟨DerivativeSupremum.normSup_eq_sSup (f := deriv ψ) ⟨L, hL⟩,
    DerivativeSupremum.normSup_eq_sSup (f := deriv (deriv ψ)) ⟨M, hM⟩, ?_,
    DerivativeSupremum.normSup_eq_sSup (f := fderiv ℝ (fderiv ℝ (CoreCutoff.theta β d))) ⟨D, hD⟩⟩
  simp_rw [norm_gradient_eq_fderiv]
  exact DerivativeSupremum.normSup_eq_sSup (f := fderiv ℝ (CoreCutoff.theta β d)) ⟨C, hC⟩

end CoreParameter
end HotSpots
