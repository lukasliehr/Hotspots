import HotSpots.Regularity.Extension.WeakPartialSupport
import HotSpots.Regularity.DifferenceQuotients.FiniteWeakArrays

/-! Every component of a finite weak array is supported in the same closed
set as its scalar component. This is derived successively from weak locality. -/
noncomputable section
set_option autoImplicit false
open MeasureTheory Set Filter

namespace HotSpots.WeakArray
variable {d m : ℕ} {D K : Set (Space d)}

theorem component_zero_off_support (ho : IsOpen D) (hK : IsClosed K) (u : graph D m)
    (hz : ∀ᵐ x ∂volume.restrict D, x ∉ K → scalarMap D m u x = 0) (w : Word d m) :
    ∀ᵐ x ∂volume.restrict D, x ∉ K → u.val w x = 0 := by
  have hcomp : ∀ (k : ℕ) (hk : k < m + 1) (z : Fin k → Fin d),
      ∀ᵐ x ∂volume.restrict D, x ∉ K → u.val ⟨⟨k, hk⟩, z⟩ x = 0 := by
    intro k
    induction k with
    | zero =>
      intro hk z
      have he : (⟨⟨0, hk⟩, z⟩ : Word d m) = root d m := by
        congr 1
        funext i
        exact Fin.elim0 i
      rw [he]
      exact hz
    | succ k ih =>
      intro hk z
      let p : Word d m := ⟨⟨k, by omega⟩, Fin.tail z⟩
      have hp : p.1.val < m := by dsimp [p]; omega
      have he : prepend (z 0) p hp = (⟨⟨k + 1, hk⟩, z⟩ : Word d m) := by
        simp only [prepend, p, Fin.cons_self_tail]
      rw [← he]
      exact (weakPartial u p hp (z 0)).zero_off_support ho hK (ih _ _)
  exact hcomp w.1.val w.1.isLt w.2

end HotSpots.WeakArray
