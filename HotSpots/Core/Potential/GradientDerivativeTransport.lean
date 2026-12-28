import HotSpots.Core.Statistics.EmpiricalStatistics

/-! Isometric transport between the original gradient and Frechet derivative. -/

noncomputable section
set_option autoImplicit false
open scoped NNReal

namespace HotSpots

variable {n : ℕ} {f : Space n → ℝ}

theorem norm_gradient_eq_fderiv (x : Space n) : ‖gradient f x‖ = ‖fderiv ℝ f x‖ := by
  rw [gradient, (InnerProductSpace.toDual ℝ (Space n)).symm.norm_map]

theorem lipschitz_fderiv_of_gradient {L : ℝ≥0} (h : LipschitzWith L (gradient f)) :
    LipschitzWith L (fderiv ℝ f) := by
  have hc := (InnerProductSpace.toDual ℝ (Space n)).isometry.lipschitz.comp h
  simpa only [one_mul, toDual_comp_gradient] using hc

theorem fderiv_hasFDerivAt_of_gradient {A : Space n →L[ℝ] Space n} {x : Space n}
    (h : HasFDerivAt (gradient f) A x) :
    HasFDerivAt (fderiv ℝ f) ((InnerProductSpace.toDual ℝ (Space n)).toContinuousLinearMap.comp A) x := by
  have hc := (InnerProductSpace.toDual ℝ (Space n)).toContinuousLinearMap.hasFDerivAt.comp x h
  change HasFDerivAt ((InnerProductSpace.toDual ℝ (Space n)) ∘ gradient f)
    ((InnerProductSpace.toDual ℝ (Space n)).toContinuousLinearMap.comp A) x at hc
  rwa [toDual_comp_gradient] at hc

end HotSpots
