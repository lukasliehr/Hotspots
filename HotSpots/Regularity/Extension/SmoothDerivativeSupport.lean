import HotSpots.Regularity.Extension.SmoothWeakArray

/-! Ordinary iterated derivatives of a compact smooth function have support
inside the support of the original function. -/
noncomputable section
set_option autoImplicit false
open Set

namespace HotSpots.Sobolev.Test
variable {d : ℕ} {D : Set (Space d)}

theorem direction_tsupport (φ : Sobolev.Test D) (v : Space d) : tsupport (φ.direction v) ⊆ tsupport φ := by
  apply closure_minimal ?_ isClosed_closure
  intro x hx
  by_contra hn
  apply hx
  change fderiv ℝ φ x v = 0
  rw [fderiv_of_notMem_tsupport ℝ hn]
  rfl

theorem iterateDirections_tsupport (φ : Sobolev.Test D) (w : List (Fin d)) :
    tsupport (φ.iterateDirections w) ⊆ tsupport φ := by
  induction w generalizing φ with
  | nil => exact subset_rfl
  | cons i w ih => exact (ih (φ.direction (EuclideanSpace.single i 1))).trans (φ.direction_tsupport _)

end HotSpots.Sobolev.Test
