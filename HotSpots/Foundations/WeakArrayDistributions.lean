import HotSpots.Foundations.FiniteWeakArrays
import HotSpots.Foundations.IteratedWeakTests

/-! Every finite array component is the indicated distributional derivative;
all permutations of its coordinate word therefore give the same L2 class. -/
noncomputable section
set_option autoImplicit false
open MeasureTheory Set Filter

namespace HotSpots.WeakArray
variable {d m : ℕ} {D : Set (Space d)}

theorem integral_word (u : graph D m) (w : Word d m) (φ : Sobolev.Test D) :
    (∫ x in D, u.val w x * φ x) =
      (-1 : ℝ) ^ w.1.val * ∫ x in D, u.val (root d m) x * φ.iterateDirections (List.ofFn w.2) x := by
  have hall : ∀ (k : ℕ) (hk : k < m + 1) (v : Fin k → Fin d) (ψ : Sobolev.Test D),
      (∫ x in D, u.val ⟨⟨k, hk⟩, v⟩ x * ψ x) =
        (-1 : ℝ) ^ k * ∫ x in D, u.val (root d m) x * ψ.iterateDirections (List.ofFn v) x := by
    intro k
    induction k with
    | zero =>
      intro hk v ψ
      have he : (⟨⟨0, hk⟩, v⟩ : Word d m) = root d m := by
        congr 1
        funext i
        exact Fin.elim0 i
      simp only [he, pow_zero, List.ofFn_zero, Sobolev.Test.iterateDirections_nil, one_mul]
    | succ k ih =>
      intro hk v ψ
      let p : Word d m := ⟨⟨k, by omega⟩, Fin.tail v⟩
      have hp : p.1.val < m := by dsimp [p]; omega
      have he : prepend (v 0) p hp = (⟨⟨k + 1, hk⟩, v⟩ : Word d m) := by
        simp only [prepend, p, Fin.cons_self_tail]
      have hweak := (weakPartial u p hp (v 0)).2.2 ψ
      rw [he] at hweak
      have hrec := ih (by omega) (Fin.tail v) (ψ.direction (EuclideanSpace.single (v 0) 1))
      change (∫ x in D, u.val p x * ψ.direction (EuclideanSpace.single (v 0) 1) x) = _ at hrec
      change (∫ x in D, u.val p x * ψ.direction (EuclideanSpace.single (v 0) 1) x) = _ at hweak
      rw [List.ofFn_succ, Sobolev.Test.iterateDirections_cons, pow_succ]
      change (∫ x in D, u.val p x * ψ.direction (EuclideanSpace.single (v 0) 1) x) =
        (-1 : ℝ) ^ k * ∫ x in D, u.val (root d m) x *
          (ψ.direction (EuclideanSpace.single (v 0) 1)).iterateDirections (List.ofFn (fun i : Fin k => v i.succ)) x at hrec
      nlinarith only [hweak, hrec]
  exact hall w.1.val w.1.isLt w.2 φ

/-- Commutation is equality of the actual L2 components, for any finite order. -/
theorem component_eq_of_perm (ho : IsOpen D) (u : graph D m) (w z : Word d m)
    (h : (List.ofFn w.2).Perm (List.ofFn z.2)) : u.val w = u.val z := by
  apply Lp.ext
  apply WeakPartial.ae_eq_of_test_integrals ho (Lp.memLp _) (Lp.memLp _)
  intro φ
  have hk : w.1.val = z.1.val := by simpa only [List.length_ofFn] using h.length_eq
  rw [integral_word u w φ, integral_word u z φ]
  rw [show (-1 : ℝ) ^ w.1.val = (-1 : ℝ) ^ z.1.val from congrArg (fun k => (-1 : ℝ) ^ k) hk,
    Sobolev.Test.iterateDirections_perm h φ]

end HotSpots.WeakArray
