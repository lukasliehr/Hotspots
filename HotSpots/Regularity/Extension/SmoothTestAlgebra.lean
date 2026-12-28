import HotSpots.Regularity.Extension.SmoothWeakArray

/-! Actual smooth products and differences, and their finite-array identities. -/
noncomputable section
set_option autoImplicit false
open MeasureTheory Set Filter

namespace HotSpots.SmoothWeakArray
variable {d m : ℕ} {D : Set (Space d)}

def sub (φ ψ : Test d) : Test d where
  toFun x := φ x - ψ x
  smooth := φ.smooth.sub ψ.smooth
  compact := φ.compact.sub ψ.compact
  supported := subset_univ _

def mul (φ ψ : Test d) : Test d where
  toFun x := φ x * ψ x
  smooth := φ.smooth.mul ψ.smooth
  compact := φ.compact.mul_right
  supported := subset_univ _

theorem sub_tsupport (φ ψ : Test d) : tsupport (sub φ ψ) ⊆ tsupport φ ∪ tsupport ψ :=
  tsupport_sub φ ψ

theorem mul_tsupport (φ ψ : Test d) : tsupport (mul φ ψ) ⊆ tsupport φ := tsupport_mul_subset_left

theorem onArray_sub (ho : IsOpen D) (φ ψ : Test d) : onArray D m (sub φ ψ) = onArray D m φ - onArray D m ψ := by
  apply WeakArray.scalarMap_injective ho
  rw [map_sub]
  apply Lp.ext
  filter_upwards [onArray_scalar_ae (D := D) (m := m) (sub φ ψ),
    onArray_scalar_ae (D := D) (m := m) φ, onArray_scalar_ae (D := D) (m := m) ψ,
    Lp.coeFn_sub (WeakArray.scalarMap D m (onArray D m φ)) (WeakArray.scalarMap D m (onArray D m ψ))]
    with x hs hφ hψ he
  rw [he, Pi.sub_apply, hφ, hψ, hs]
  rfl

theorem direction_sub (φ ψ : Test d) (v : Space d) :
    (sub φ ψ).direction v = sub (φ.direction v) (ψ.direction v) := by
  ext x
  change fderiv ℝ (fun y => φ y - ψ y) x v = fderiv ℝ φ x v - fderiv ℝ ψ x v
  rw [fderiv_fun_sub (φ.smooth.differentiable (by simp) x) (ψ.smooth.differentiable (by simp) x)]
  rfl

theorem iterateDirections_sub (φ ψ : Test d) (w : List (Fin d)) :
    (sub φ ψ).iterateDirections w = sub (φ.iterateDirections w) (ψ.iterateDirections w) := by
  induction w generalizing φ ψ with
  | nil => rfl
  | cons i w ih =>
    simp only [Sobolev.Test.iterateDirections_cons, direction_sub, ih]

end HotSpots.SmoothWeakArray
