import HotSpots.Regularity.SmoothHeat.SpaceTimeJetAssembly

/-! Actual derivatives of separated time-space factors, used only in
finite spectral sums before passing uniform derivative limits. -/
noncomputable section
set_option autoImplicit false
open Set Filter
open scoped Topology ContDiff

namespace HotSpots.ClassicalPDE
variable {d : ℕ} {a : ℝ → ℝ} {g : Space d → ℝ} {t a' : ℝ} {x : Space d}

theorem separated_differentiableAt (ha : DifferentiableAt ℝ a t)
    (hg : DifferentiableAt ℝ g x) :
    DifferentiableAt ℝ (fun p : ℝ × Space d => a p.1 * g p.2) (t, x) :=
  (ha.comp (t, x) differentiableAt_fst).mul (hg.comp (t, x) differentiableAt_snd)

theorem separated_time_direction (ha : HasDerivAt a a' t)
    (hg : DifferentiableAt ℝ g x) :
    fderiv ℝ (fun p : ℝ × Space d => a p.1 * g p.2) (t, x) timeDirection = a' * g x := by
  have h₁ : HasFDerivAt (fun p : ℝ × Space d => a p.1)
      (a' • ContinuousLinearMap.fst ℝ ℝ (Space d)) (t, x) := by
    simpa only [Function.comp_def] using!
      ha.comp_hasFDerivAt (t, x) (ContinuousLinearMap.fst ℝ ℝ (Space d)).hasFDerivAt
  have h₂ : HasFDerivAt (fun p : ℝ × Space d => g p.2)
      ((fderiv ℝ g x).comp (ContinuousLinearMap.snd ℝ ℝ (Space d))) (t, x) := by
    simpa only [Function.comp_def] using!
      hg.hasFDerivAt.comp (t, x) (ContinuousLinearMap.snd ℝ ℝ (Space d)).hasFDerivAt
  have h := h₁.mul h₂
  change HasFDerivAt (fun p : ℝ × Space d => a p.1 * g p.2) _ (t, x) at h
  rw [h.fderiv]
  simp [timeDirection, mul_comm]

theorem separated_space_direction (ha : DifferentiableAt ℝ a t)
    (hg : DifferentiableAt ℝ g x) (v : Space d) :
    fderiv ℝ (fun p : ℝ × Space d => a p.1 * g p.2) (t, x) (spatialDirection v) =
      a t * fderiv ℝ g x v := by
  have h₁ : HasFDerivAt (fun p : ℝ × Space d => a p.1)
      ((fderiv ℝ a t).comp (ContinuousLinearMap.fst ℝ ℝ (Space d))) (t, x) := by
    simpa only [Function.comp_def] using!
      ha.hasFDerivAt.comp (t, x) (ContinuousLinearMap.fst ℝ ℝ (Space d)).hasFDerivAt
  have h₂ : HasFDerivAt (fun p : ℝ × Space d => g p.2)
      ((fderiv ℝ g x).comp (ContinuousLinearMap.snd ℝ ℝ (Space d))) (t, x) := by
    simpa only [Function.comp_def] using!
      hg.hasFDerivAt.comp (t, x) (ContinuousLinearMap.snd ℝ ℝ (Space d)).hasFDerivAt
  have h := h₁.mul h₂
  change HasFDerivAt (fun p : ℝ × Space d => a p.1 * g p.2) _ (t, x) at h
  rw [h.fderiv]
  simp [spatialDirection]

end HotSpots.ClassicalPDE
