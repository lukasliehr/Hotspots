import HotSpots.Regularity.BoundaryH2.HalfSpaceGeometry
import HotSpots.Sobolev.Calculus.SmoothMultiplier
import HotSpots.Regularity.DifferenceQuotients.FiniteWeakCutoff
import HotSpots.Regularity.Extension.BoxClosureCutoff

/-! Compactly localizing inside a half box gives an actual H1 test on the
whole half space, with no vanishing condition on the physical flat face. -/
noncomputable section
set_option autoImplicit false
open MeasureTheory Set Filter Metric
open scoped ContDiff

namespace HotSpots.SmoothCutoff
variable {d : ℕ}

theorem gradient_bound (η : Coefficient d) : ∃ C : ℝ, 0 ≤ C ∧ ∀ x, ‖gradient η x‖ ≤ C := by
  obtain ⟨C, hC⟩ := (η.compact.fderiv ℝ).exists_bound_of_continuous (η.smooth.continuous_fderiv (by simp))
  refine ⟨max C 0, le_max_right _ _, fun x => ?_⟩
  have he : ‖gradient η x‖ = ‖fderiv ℝ η x‖ := (InnerProductSpace.toDual ℝ (Space d)).symm.norm_map _
  rw [he]
  exact (hC x).trans (le_max_left _ _)

theorem weak_mul {D : Set (Space d)} (η : Coefficient d) {f : Space d → ℝ} {G : Space d → Space d}
    (hf : HasH1Gradient D f G) :
    HasH1Gradient D (fun x => η x * f x) (fun x => η x • G x + f x • gradient η x) := by
  obtain ⟨C, _, hC⟩ := gradient_bound η
  exact hf.smooth_mul η.smooth (Eventually.of_forall (norm_le_bound η)) (Eventually.of_forall hC)

end HotSpots.SmoothCutoff

namespace HotSpots.Rectangles
variable {n : ℕ} {R : ℝ}

theorem cutoff_halfSpace (hR : 0 < R) (η : SmoothCutoff.Coefficient (n + 1))
    (hη : tsupport η ⊆ fullBox (n + 1) R)
    {f : Space (n + 1) → ℝ} {G : Space (n + 1) → Space (n + 1)}
    (hf : HasH1Gradient (halfBox n R) f G) :
    HasH1Gradient (halfSpace n) ((halfBox n R).indicator (fun x => η x * f x))
      ((halfBox n R).indicator (fun x => η x • G x + f x • gradient η x)) := by
  apply (SmoothCutoff.weak_mul η hf).extend_of_scalar_support (halfBox_open _ _)
    (by rw [halfBox_eq_halfSpace_inter hR]; exact inter_subset_left)
    (box_open _ _) (box_bounded _ _) (by rw [halfBox_eq_halfSpace_inter hR]; exact Subset.rfl)
    η.compact hη
  exact Eventually.of_forall fun x hx => by rw [image_eq_zero_of_notMem_tsupport hx, zero_mul]

theorem cutoff_halfSpace_support (η : SmoothCutoff.Coefficient (n + 1))
    (f : Space (n + 1) → ℝ) :
    ∀ x, x ∉ tsupport η → (halfBox n R).indicator (fun y => η y * f y) x = 0 := by
  intro x hx
  by_cases hm : x ∈ halfBox n R
  · rw [indicator_of_mem hm, image_eq_zero_of_notMem_tsupport hx, zero_mul]
  · exact indicator_of_notMem hm _

theorem exists_energy_cutoff {r R : ℝ} (hrR : r < R) :
    ∃ η : SmoothCutoff.Coefficient (n + 1), tsupport η ⊆ fullBox (n + 1) R ∧
      (∀ x, 0 ≤ η x ∧ η x ≤ 1) ∧ (∀ x ∈ closure (fullBox (n + 1) r), η x = 1) := by
  obtain ⟨f, hf, hc, hs, hrange, δ, hδ, hone⟩ := Mollification.exists_compact_cutoff
    (box_bounded (fun _ : Fin (n + 1) => -r) (fun _ => r)).isCompact_closure
    (box_open _ _) (box_bounded _ _) (closure_fullBox_subset hrR)
  refine ⟨⟨f, hf, hc, subset_univ _⟩, hs, hrange, ?_⟩
  intro x hx
  exact hone x (self_subset_cthickening _ hx)

end HotSpots.Rectangles
