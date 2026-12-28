import HotSpots.Regularity.DifferenceQuotients.WeakTestDerivatives

/-! Finite iterated derivatives of compact tests are independent of word order. -/
noncomputable section
set_option autoImplicit false
open Set

namespace HotSpots.Sobolev.Test
variable {d : ℕ} {D : Set (Space d)}

@[ext] theorem ext {φ ψ : Sobolev.Test D} (h : ∀ x, φ x = ψ x) : φ = ψ := by
  cases φ with
  | mk f hf hc hs =>
    cases ψ with
    | mk g hg hd ht =>
      have he : f = g := funext h
      cases he
      rfl

theorem direction_commute_eq (φ : Sobolev.Test D) (v w : Space d) :
    (φ.direction v).direction w = (φ.direction w).direction v := by
  ext x
  exact φ.direction_commute v w x

def iterateDirections (φ : Sobolev.Test D) (w : List (Fin d)) : Sobolev.Test D :=
  w.foldl (fun ψ a => ψ.direction (EuclideanSpace.single a 1)) φ

theorem iterateDirections_nil (φ : Sobolev.Test D) : φ.iterateDirections [] = φ := rfl

theorem iterateDirections_cons (φ : Sobolev.Test D) (a : Fin d) (w : List (Fin d)) :
    φ.iterateDirections (a :: w) = (φ.direction (EuclideanSpace.single a 1)).iterateDirections w := rfl

theorem iterateDirections_perm {w z : List (Fin d)} (h : w.Perm z) (φ : Sobolev.Test D) :
    φ.iterateDirections w = φ.iterateDirections z := by
  induction h generalizing φ with
  | nil => rfl
  | cons a h ih => exact ih (φ.direction (EuclideanSpace.single a 1))
  | swap a b w =>
    simp only [iterateDirections_cons]
    rw [direction_commute_eq]
  | trans h₁ h₂ ih₁ ih₂ => exact (ih₁ φ).trans (ih₂ φ)

end HotSpots.Sobolev.Test
