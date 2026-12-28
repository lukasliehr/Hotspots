import HotSpots.Heat.Semigroup.StepResolvent
import HotSpots.Spectrum.Forms.MixedResolvent

/-! Positive-step variational equations in the actual weighted gradient
energy on any complete form subspace. -/

noncomputable section
set_option autoImplicit false
open MeasureTheory Set

namespace HotSpots.WeightedSobolev

variable {d : ℕ} {K : Set (Space d)} (W : Weight K) (S : Submodule ℝ (graph W)) [CompleteSpace S]
def stepInclusion : S →L[ℝ] ScalarL2 W := subspaceScalarMap W S

variable (hJ : ‖stepInclusion W S‖ ≤ 1)

def subspaceStepLift (s : ℝ) (hs : 0 < s) : ScalarL2 W →L[ℝ] S :=
  Variational.stepLift (V := S) (H := ScalarL2 W) (stepInclusion W S) hJ s hs

theorem subspace_step_variational (s : ℝ) (hs : 0 < s) (f : ScalarL2 W) (v : S) :
    inner ℝ (scalarMap W (subspaceStepLift W S hJ s hs f).val)
      (scalarMap W v.val) + s * energy W
        (subspaceStepLift W S hJ s hs f).val v.val =
      inner ℝ f (scalarMap W v.val) := by
  have h : inner ℝ (stepInclusion W S (subspaceStepLift W S hJ s hs f)) (stepInclusion W S v) +
      s * Variational.energy (stepInclusion W S) (subspaceStepLift W S hJ s hs f) v =
        inner ℝ f (stepInclusion W S v) := by
    apply Variational.stepLift_variational (V := S) (H := ScalarL2 W)
  change inner ℝ (scalarMap W (subspaceStepLift W S hJ s hs f).val) (scalarMap W v.val) +
    s * Variational.energy (subspaceScalarMap W S) (subspaceStepLift W S hJ s hs f) v =
      inner ℝ f (scalarMap W v.val) at h
  rw [subspace_variational_energy W S] at h
  exact h

theorem subspace_step_unique (s : ℝ) (hs : 0 < s) (f : ScalarL2 W) (u : S)
    (hu : ∀ v : S, inner ℝ (scalarMap W u.val) (scalarMap W v.val) + s * energy W u.val v.val =
      inner ℝ f (scalarMap W v.val)) :
    u = subspaceStepLift W S hJ s hs f := by
  apply Variational.stepLift_unique (V := S) (H := ScalarL2 W)
  intro v
  change inner ℝ (scalarMap W u.val) (scalarMap W v.val) +
    s * Variational.energy (subspaceScalarMap W S) u v = inner ℝ f (scalarMap W v.val)
  rw [subspace_variational_energy W S]
  exact hu v

end HotSpots.WeightedSobolev
