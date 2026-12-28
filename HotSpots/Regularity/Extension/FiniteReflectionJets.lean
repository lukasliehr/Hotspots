import HotSpots.Regularity.Extension.FiniteReflectionCoefficients
import HotSpots.Regularity.Extension.SmoothTestOperations
import HotSpots.Regularity.Extension.FiniteSmoothGluing

/-! The actual reflected smooth derivatives, their chain rule, and matching
jets give finite weak arrays across the flat interface. -/
noncomputable section
set_option autoImplicit false
open MeasureTheory Set Filter

namespace HotSpots.FiniteReflection
open SmoothWeakArray Cylinder
variable {n m : ℕ}

theorem node_neg (j : Fin m) : node j < 0 := by
  dsimp [node]
  have := Nat.cast_nonneg (α := ℝ) j.val
  linarith

theorem node_ne_zero (j : Fin m) : node j ≠ 0 := ne_of_lt (node_neg j)

def normalCount (w : WeakArray.Word (n + 1) m) : ℕ := (List.ofFn w.2).count 0

theorem normalCount_le (w : WeakArray.Word (n + 1) m) : normalCount w ≤ w.1.val := by
  simpa only [normalCount, List.length_ofFn] using List.count_le_length (a := (0 : Fin (n + 1))) (l := List.ofFn w.2)

theorem normalCount_prepend (w : WeakArray.Word (n + 1) m) (hw : w.1.val < m) (i : Fin (n + 1)) :
    normalCount (WeakArray.prepend i w hw) = normalCount w + if i = 0 then 1 else 0 := by
  simp [normalCount, WeakArray.prepend, List.ofFn_succ, List.count_cons, Nat.add_comm]

def factor (w : WeakArray.Word (n + 1) m) (j : Fin m) : ℝ := coefficient m j * node j ^ normalCount w

theorem factor_prepend (w : WeakArray.Word (n + 1) m) (hw : w.1.val < m) (i : Fin (n + 1)) (j : Fin m) :
    factor (WeakArray.prepend i w hw) j = factor w j * if i = 0 then node j else 1 := by
  rw [factor, normalCount_prepend]
  split_ifs <;> simp [factor, pow_succ, mul_assoc]

def leftJet (φ : Test (n + 1)) (w : WeakArray.Word (n + 1) m) : Test (n + 1) :=
  weightedSum (factor w) (fun j => axial (node j) (node_ne_zero j) (SmoothWeakArray.component φ w))

theorem leftJet_apply (φ : Test (n + 1)) (w : WeakArray.Word (n + 1) m) (x : Space (n + 1)) :
    leftJet φ w x = ∑ j : Fin m, factor w j * SmoothWeakArray.component φ w (AxialScaling.linear n (node j) x) := rfl

theorem rightJet_fderiv (φ : Test (n + 1)) (w : WeakArray.Word (n + 1) m)
    (hw : w.1.val < m) (i : Fin (n + 1)) (x : Space (n + 1)) :
    fderiv ℝ (SmoothWeakArray.component φ w) x (EuclideanSpace.single i 1) =
      SmoothWeakArray.component φ (WeakArray.prepend i w hw) x := by
  rw [SmoothWeakArray.component_prepend, Sobolev.Test.direction_apply]

theorem leftJet_fderiv (φ : Test (n + 1)) (w : WeakArray.Word (n + 1) m)
    (hw : w.1.val < m) (i : Fin (n + 1)) (x : Space (n + 1)) :
    fderiv ℝ (leftJet φ w) x (EuclideanSpace.single i 1) = leftJet φ (WeakArray.prepend i w hw) x := by
  rw [leftJet, weightedSum_fderiv, leftJet_apply]
  apply Finset.sum_congr rfl
  intro j _
  rw [axial_fderiv, rightJet_fderiv φ w hw, factor_prepend]
  ring

theorem leftJet_match (φ : Test (n + 1)) (w : WeakArray.Word (n + 1) m)
    (hw : w.1.val < m) (y : Space n) :
    leftJet φ w (point n (0, y)) = SmoothWeakArray.component φ w (point n (0, y)) := by
  simp only [leftJet_apply, AxialScaling.linear_zero_axis, factor]
  exact jet_matching (lt_of_le_of_lt (normalCount_le w) hw) _

def smoothExtension {a b : ℝ} {B : Set (Space n)} (ha : a < 0) (hb : 0 < b)
    (ho : IsOpen B) (hB : Bornology.IsBounded B) (hc : Convex ℝ B) (hn : B.Nonempty)
    (φ : Test (n + 1)) : WeakArray.graph (slab a b B) m :=
  ⟨FiniteSmoothGluing.ambient ha.le hb.le ho (leftJet φ) (SmoothWeakArray.component φ),
    FiniteSmoothGluing.ambient_mem ha hb ho hB hc hn (leftJet φ) (SmoothWeakArray.component φ)
      (leftJet_fderiv φ) (rightJet_fderiv φ) (fun w hw y _ => leftJet_match φ w hw y)⟩

theorem smoothExtension_component_ae {a b : ℝ} {B : Set (Space n)} (ha : a < 0) (hb : 0 < b)
    (ho : IsOpen B) (hB : Bornology.IsBounded B) (hc : Convex ℝ B) (hn : B.Nonempty)
    (φ : Test (n + 1)) (w : WeakArray.Word (n + 1) m) :
    (smoothExtension ha hb ho hB hc hn φ).val w =ᵐ[volume.restrict (slab a b B)]
      joinAt 0 (leftJet φ w) (SmoothWeakArray.component φ w) (fun _ => 0) :=
  FiniteSmoothGluing.scalar_ae ha.le hb.le ho _ _

end HotSpots.FiniteReflection
