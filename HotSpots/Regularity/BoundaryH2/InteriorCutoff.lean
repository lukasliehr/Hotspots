import HotSpots.Regularity.BoundaryH2.InteriorGeometry
import HotSpots.Regularity.BoundaryH2.HalfSpaceCutoff

/-! A compact interior cutoff extends an actual weak pair to the whole space. -/
noncomputable section
set_option autoImplicit false
open MeasureTheory Set Filter

namespace HotSpots.Rectangles
variable {n : ℕ} {R : ℝ}

theorem cutoff_wholeSpace (_hR : 0 < R) (η : SmoothCutoff.Coefficient (n + 1))
    (hη : tsupport η ⊆ fullBox (n + 1) R)
    {f : Space (n + 1) → ℝ} {G : Space (n + 1) → Space (n + 1)}
    (hf : HasH1Gradient (interiorBox n R) f G) :
    HasH1Gradient (wholeSpace n) ((interiorBox n R).indicator (fun x => η x * f x))
      ((interiorBox n R).indicator (fun x => η x • G x + f x • gradient η x)) := by
  apply (SmoothCutoff.weak_mul η hf).extend_of_scalar_support (interiorBox_open _ _)
    (subset_univ _) (box_open _ _) (box_bounded _ _) (by simp only [wholeSpace, univ_inter]; exact Subset.rfl)
    η.compact hη
  exact Eventually.of_forall fun x hx => by rw [image_eq_zero_of_notMem_tsupport hx, zero_mul]

end HotSpots.Rectangles
