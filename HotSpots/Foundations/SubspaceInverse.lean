import HotSpots.Foundations.SubcriticalForm
import HotSpots.Foundations.SubspaceStep

/-! Coercive inverse identities in actual gradient coordinates on a fixed
complete graph subspace. The subspace is kept abstract during transport. -/
noncomputable section
set_option autoImplicit false
open MeasureTheory Set
namespace HotSpots.WeightedSobolev
variable {d : ℕ} {D : Set (Space d)} (W : Weight D)
  (S : Submodule ℝ (graph W)) [CompleteSpace S]
  {κ μ : ℝ} (hμ : 0 ≤ μ) (hgap : μ < κ)
  (hbound : ∀ u : S, κ * ‖scalarMap W u.val‖ ^ 2 ≤ energy W u.val u.val)
include hbound

theorem subspace_inverse_lower_bound (u : S) :
    κ * ‖stepInclusion W S u‖ ^ 2 ≤ Variational.energy (stepInclusion W S) u u := by
  change κ * ‖scalarMap W u.val‖ ^ 2 ≤ Variational.energy (subspaceScalarMap W S) u u
  rw [subspace_variational_energy]
  exact hbound u

def subspaceInverseData :
    { L : ScalarL2 W →L[ℝ] S //
      (∀ (f : ScalarL2 W) (v : S), energy W (L f).val v.val - μ * inner ℝ (scalarMap W (L f).val) (scalarMap W v.val) = inner ℝ f (scalarMap W v.val)) ∧
      (∀ (f : ScalarL2 W) (u : S), (∀ v : S, energy W u.val v.val - μ * inner ℝ (scalarMap W u.val) (scalarMap W v.val) = inner ℝ f (scalarMap W v.val)) → u = L f) ∧
      (∀ f : ScalarL2 W, ‖scalarMap W (L f).val‖ ≤ ‖f‖ / (κ - μ)) } := by
  have hB : ∀ u : S, κ * ‖stepInclusion W S u‖ ^ 2 ≤ Variational.energy (stepInclusion W S) u u := by
    intro u
    exact subspace_inverse_lower_bound (d := d) (D := D) W S (κ := κ) hbound u
  let P := @Variational.subcriticalData S (ScalarL2 W)
    (inferInstance : NormedAddCommGroup S) (inferInstance : InnerProductSpace ℝ S)
    (inferInstance : CompleteSpace S) (inferInstance : NormedAddCommGroup (ScalarL2 W))
    (inferInstance : InnerProductSpace ℝ (ScalarL2 W)) (inferInstance : CompleteSpace (ScalarL2 W))
    (stepInclusion W S) κ μ hμ hgap hB
  let L := P.val
  have hL := P.property.1
  have huniq := P.property.2.1
  have hnorm := P.property.2.2
  refine ⟨L, ?_, ?_, hnorm⟩
  · intro f v
    exact (congrArg
      (fun a : ℝ => a - μ * inner ℝ (scalarMap W (L f).val) (scalarMap W v.val))
      (subspace_variational_energy W S (L f) v)).symm.trans (hL f v)
  · intro f u hu
    apply huniq f u
    intro v
    exact (congrArg
      (fun a : ℝ => a - μ * inner ℝ (scalarMap W u.val) (scalarMap W v.val))
      (subspace_variational_energy W S u v)).trans (hu v)


def subspaceInverseLift : ScalarL2 W →L[ℝ] S := (subspaceInverseData W S hμ hgap hbound).val

theorem subspace_inverse_variational (f : ScalarL2 W) (v : S) :
    energy W (subspaceInverseLift W S hμ hgap hbound f).val v.val -
      μ * inner ℝ (scalarMap W (subspaceInverseLift W S hμ hgap hbound f).val) (scalarMap W v.val) =
        inner ℝ f (scalarMap W v.val) :=
  (subspaceInverseData W S hμ hgap hbound).property.1 f v

theorem subspace_inverse_unique (f : ScalarL2 W) (u : S)
    (hu : ∀ v : S, energy W u.val v.val - μ * inner ℝ (scalarMap W u.val) (scalarMap W v.val) =
      inner ℝ f (scalarMap W v.val)) : u = subspaceInverseLift W S hμ hgap hbound f :=
  (subspaceInverseData W S hμ hgap hbound).property.2.1 f u hu

theorem subspace_inverse_norm_le (f : ScalarL2 W) :
    ‖scalarMap W (subspaceInverseLift W S hμ hgap hbound f).val‖ ≤ ‖f‖ / (κ - μ) :=
  (subspaceInverseData W S hμ hgap hbound).property.2.2 f

end HotSpots.WeightedSobolev
