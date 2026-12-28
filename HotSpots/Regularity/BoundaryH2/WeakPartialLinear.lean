import HotSpots.Regularity.DifferenceQuotients.WeakPartial

/-! Finite linear operations on actual one-direction weak pairs. -/
noncomputable section
set_option autoImplicit false
open MeasureTheory Set Filter

namespace HotSpots.HasWeakPartial
variable {d : ℕ} {D : Set (Space d)} {v : Space d}
  {f g F G : Space d → ℝ}

theorem zero (D : Set (Space d)) (v : Space d) : HasWeakPartial D v (fun _ => 0) (fun _ => 0) := by
  refine ⟨MemLp.zero, MemLp.zero, ?_⟩
  intro φ
  simp only [zero_mul, integral_zero, neg_zero]

theorem neg (h : HasWeakPartial D v f g) : HasWeakPartial D v (-f) (-g) := by
  refine ⟨h.1.neg, h.2.1.neg, ?_⟩
  intro φ
  simp only [Pi.neg_apply, neg_mul, integral_neg]
  linarith [h.2.2 φ]

theorem add (h : HasWeakPartial D v f g) (h' : HasWeakPartial D v F G) :
    HasWeakPartial D v (f + F) (g + G) := by
  simpa only [sub_neg_eq_add] using h.sub h'.neg

theorem smul (h : HasWeakPartial D v f g) (c : ℝ) :
    HasWeakPartial D v (c • f) (c • g) := by
  refine ⟨h.1.const_smul c, h.2.1.const_smul c, ?_⟩
  intro φ
  simp only [Pi.smul_apply, smul_eq_mul, mul_assoc, integral_const_mul]
  rw [h.2.2 φ]
  ring

theorem sum {I : Type*} (s : Finset I) (f g : I → Space d → ℝ)
    (h : ∀ i ∈ s, HasWeakPartial D v (f i) (g i)) :
    HasWeakPartial D v (∑ i ∈ s, f i) (∑ i ∈ s, g i) := by
  classical
  revert h
  induction s using Finset.induction_on with
  | empty => intro _; simpa only [Finset.sum_empty] using! zero D v
  | @insert i s hi ih =>
    intro h
    rw [Finset.sum_insert hi, Finset.sum_insert hi]
    exact (h i (Finset.mem_insert_self i s)).add
      (ih (fun j hj => h j (Finset.mem_insert_of_mem hj)))

end HotSpots.HasWeakPartial
