import HotSpots.Regularity.Extension.AxialBoxDensity
import HotSpots.Regularity.Extension.WeakArrayDomainEquiv

/-! Exact coordinate identities relate the slab extension to the literal
last-coordinate half boxes in the selected proof statement. -/
noncomputable section
set_option autoImplicit false
open MeasureTheory Set Filter

namespace HotSpots.Rectangles
variable {n : ℕ}

def axisSwap (n : ℕ) : Fin (n + 1) ≃ Fin (n + 1) := Equiv.swap 0 (Fin.last n)

theorem axisSwap_apply_zero (n : ℕ) : axisSwap n 0 = Fin.last n := Equiv.swap_apply_left _ _

theorem axisSwap_apply_last (n : ℕ) : axisSwap n (Fin.last n) = 0 := Equiv.swap_apply_right _ _

theorem axisSwap_involutive (n : ℕ) : Function.Involutive (axisSwap n) := Equiv.swap_apply_self _ _

theorem permute_axisSwap_twice (x : Space (n + 1)) : permute (axisSwap n) (permute (axisSwap n) x) = x := by
  apply PiLp.ext
  intro i
  simp only [permute_apply, axisSwap, Equiv.symm_swap, Equiv.swap_apply_self]

theorem axisSwap_halfBox (n : ℕ) (R : ℝ) : permute (axisSwap n) ⁻¹' halfBox n R = axialBox n R := by
  rw [halfBox, permute_box, axialBox_eq_box]
  congr 1
  funext i
  have he : axisSwap n i = Fin.last n ↔ i = 0 := by
    rw [← axisSwap_apply_zero n, Equiv.apply_eq_iff_eq]
  simp only [Function.comp_apply, halfLower, he]

theorem axisSwap_axialBox (n : ℕ) (R : ℝ) : permute (axisSwap n) ⁻¹' axialBox n R = halfBox n R := by
  rw [← axisSwap_halfBox n R]
  ext x
  change permute (axisSwap n) (permute (axisSwap n) x) ∈ halfBox n R ↔ x ∈ halfBox n R
  rw [permute_axisSwap_twice]

def extendedBox (n : ℕ) (a r : ℝ) : Set (Space (n + 1)) :=
  box (fun i => if i = Fin.last n then a else -r) (fun _ => r)

theorem axisSwap_extendedBox (n : ℕ) (a r : ℝ) :
    permute (axisSwap n) ⁻¹' Cylinder.slab a r (fullBox n r) = extendedBox n a r := by
  have hs : Cylinder.slab a r (fullBox n r) = box (fun i => if i = 0 then a else -r) (fun _ => r) := by
    ext x
    change (x 0 ∈ Ioo a r ∧ ∀ i : Fin n, x i.succ ∈ Ioo (-r) r) ↔
      ∀ i : Fin (n + 1), x i ∈ Ioo (if i = 0 then a else -r) r
    rw [Fin.forall_fin_succ]
    simp
  rw [hs, permute_box]
  unfold extendedBox
  congr 1
  funext i
  have he : axisSwap n i = 0 ↔ i = Fin.last n := by
    rw [← axisSwap_apply_last n, Equiv.apply_eq_iff_eq]
  simp only [Function.comp_apply, he]

theorem halfBox_subset_extended {a r : ℝ} (ha : a ≤ 0) : halfBox n r ⊆ extendedBox n a r := by
  apply box_subset
  · intro i
    unfold halfLower
    split_ifs <;> linarith
  · exact fun _ => le_rfl

end HotSpots.Rectangles
