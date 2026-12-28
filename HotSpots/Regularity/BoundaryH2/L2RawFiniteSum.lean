import HotSpots.Regularity.BoundaryH2.L2RawEstimates

/-! Finite sums and differences of actual L2 functions, with norm bounds. -/
noncomputable section
set_option autoImplicit false
open MeasureTheory Set Filter

namespace HotSpots.L2Raw
variable {α E F I : Type*} [MeasurableSpace α] {μ : Measure α}
  [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [NormedAddCommGroup F] [InnerProductSpace ℝ F]

theorem size_norm_congr {f : α → E} {g : α → F} (hf : MemLp f 2 μ) (hg : MemLp g 2 μ)
    (he : ∀ᵐ x ∂μ, ‖f x‖ = ‖g x‖) : size μ f = size μ g := by
  apply (sq_eq_sq₀ (size_nonneg _) (size_nonneg _)).mp
  rw [size_sq hf, size_sq hg]
  apply integral_congr_ae
  filter_upwards [he] with x hx
  rw [hx]

theorem size_neg {f : α → E} (hf : MemLp f 2 μ) : size μ (-f) = size μ f := by
  apply size_norm_congr hf.neg hf
  exact Eventually.of_forall fun x => norm_neg (f x)

theorem size_sub_le {f g : α → E} (hf : MemLp f 2 μ) (hg : MemLp g 2 μ) :
    size μ (f - g) ≤ size μ f + size μ g := by
  rw [sub_eq_add_neg, ← size_neg hg]
  exact size_add_le hf hg.neg

theorem memLp_sum (s : Finset I) (f : I → α → E) (h : ∀ i ∈ s, MemLp (f i) 2 μ) :
    MemLp (∑ i ∈ s, f i) 2 μ := by
  classical
  revert h
  induction s using Finset.induction_on with
  | empty => intro _; simpa only [Finset.sum_empty] using (MemLp.zero : MemLp (0 : α → E) 2 μ)
  | @insert i s hi ih =>
    intro h
    rw [Finset.sum_insert hi]
    exact (h i (Finset.mem_insert_self i s)).add (ih (fun j hj => h j (Finset.mem_insert_of_mem hj)))

theorem size_sum_le (s : Finset I) (f : I → α → E) (h : ∀ i ∈ s, MemLp (f i) 2 μ) :
    size μ (∑ i ∈ s, f i) ≤ ∑ i ∈ s, size μ (f i) := by
  classical
  revert h
  induction s using Finset.induction_on with
  | empty => intro _; simp [size]
  | @insert i s hi ih =>
    intro h
    have hr : ∀ j ∈ s, MemLp (f j) 2 μ := fun j hj => h j (Finset.mem_insert_of_mem hj)
    rw [Finset.sum_insert hi, Finset.sum_insert hi]
    have hb := size_add_le (h i (Finset.mem_insert_self i s)) (memLp_sum s f hr)
    have ht := ih hr
    linarith

theorem size_sum_le_card (s : Finset I) (f : I → α → E) (h : ∀ i ∈ s, MemLp (f i) 2 μ)
    {B : ℝ} (hb : ∀ i ∈ s, size μ (f i) ≤ B) : size μ (∑ i ∈ s, f i) ≤ s.card * B := by
  have hs := (size_sum_le s f h).trans (Finset.sum_le_sum hb)
  simpa only [Finset.sum_const, nsmul_eq_mul] using hs

end HotSpots.L2Raw
