import HotSpots.Regularity.DifferenceQuotients.WeakPartialCommutation

/-! Truncating finite weak arrays and taking a coordinate derivative retain
all lower-order weak identities. -/
noncomputable section
set_option autoImplicit false
open MeasureTheory Set Filter

namespace HotSpots.WeakArray
variable {d m M : ℕ} {D : Set (Space d)}

def raiseWord (h : m ≤ M) (w : Word d m) : Word d M :=
  ⟨⟨w.1.val, by have := w.1.isLt; omega⟩, w.2⟩

theorem raiseWord_root (h : m ≤ M) : raiseWord h (root d m) = root d M := rfl

theorem raiseWord_prepend (h : m ≤ M) (a : Fin d) (w : Word d m) (hw : w.1.val < m) :
    raiseWord h (prepend a w hw) = prepend a (raiseWord h w) (by change w.1.val < M; omega) := rfl

def truncate (h : m ≤ M) (u : graph D M) : graph D m := by
  refine ⟨WithLp.toLp 2 (fun w => u.val (raiseWord h w)), (mem_graph_iff _).mpr ?_⟩
  intro w hw a
  change HasWeakPartial D (EuclideanSpace.single a 1) (u.val (raiseWord h w))
    (u.val (raiseWord h (prepend a w hw)))
  rw [raiseWord_prepend]
  exact weakPartial u (raiseWord h w) (by change w.1.val < M; omega) a

theorem truncate_apply (h : m ≤ M) (u : graph D M) (w : Word d m) :
    (truncate h u).val w = u.val (raiseWord h w) := rfl

theorem truncate_scalar (h : m ≤ M) (u : graph D M) : scalarMap D m (truncate h u) = scalarMap D M u := rfl

def derivativeArray (ho : IsOpen D) (a : Fin d) (u : graph D (m + 1)) : graph D m := by
  let lift : Word d m → Word d (m + 1) := raiseWord (Nat.le_succ m)
  have hlen (w : Word d m) : (lift w).1.val < m + 1 := w.1.isLt
  refine ⟨WithLp.toLp 2 (fun w => u.val (prepend a (lift w) (hlen w))), (mem_graph_iff _).mpr ?_⟩
  intro w hw b
  change HasWeakPartial D (EuclideanSpace.single b 1) (u.val (prepend a (lift w) (hlen w)))
    (u.val (prepend a (lift (prepend b w hw)) (hlen (prepend b w hw))))
  have hp : (prepend a (lift w) (hlen w)).1.val < m + 1 := by
    change w.1.val + 1 < m + 1
    omega
  have hd := weakPartial u (prepend a (lift w) (hlen w)) hp b
  have he := commute_two ho u b a (lift w) (by change w.1.val + 2 ≤ m + 1; omega)
  rw [he] at hd
  exact hd

theorem derivativeArray_apply (ho : IsOpen D) (a : Fin d) (u : graph D (m + 1)) (w : Word d m) :
    (derivativeArray ho a u).val w =
      u.val (prepend a (raiseWord (Nat.le_succ m) w) w.1.isLt) := rfl

theorem derivativeArray_scalar_weak (ho : IsOpen D) (a : Fin d) (u : graph D (m + 1)) :
    HasWeakPartial D (EuclideanSpace.single a 1) (scalarMap D (m + 1) u)
      (scalarMap D m (derivativeArray ho a u)) :=
  weakPartial u (root d (m + 1)) (by change 0 < m + 1; omega) a

end HotSpots.WeakArray
