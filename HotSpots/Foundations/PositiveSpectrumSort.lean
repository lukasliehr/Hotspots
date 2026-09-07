import Mathlib

/-!
# Enumerating a positive family with finite upper level sets

Repeatedly choose a maximum outside the finite set already chosen. Finiteness
of every positive upper level proves that the resulting enumeration is onto.
-/

noncomputable section
set_option autoImplicit false

namespace HotSpots.PositiveSpectrumSort

variable {ι : Type*} [Infinite ι] (f : ι → ℝ) (hp : ∀ i, 0 < f i)
  (hf : ∀ δ > 0, {i | δ ≤ f i}.Finite)

local instance : DecidableEq ι := Classical.decEq ι

include hp hf in
theorem exists_max_outside (s : Finset ι) :
    ∃ i, i ∉ s ∧ ∀ j, j ∉ s → f j ≤ f i := by
  obtain ⟨a, ha⟩ := s.exists_notMem
  let S := {i | f a ≤ f i} \ (s : Set ι)
  have hS : S.Finite := (hf (f a) (hp a)).sdiff
  obtain ⟨i, hi, hmax⟩ := Set.exists_max_image S f hS ⟨a, (show f a ≤ f a from le_rfl), ha⟩
  refine ⟨i, hi.2, fun j hj => ?_⟩
  by_cases hja : f a ≤ f j
  · exact hmax j ⟨hja, hj⟩
  · exact (le_of_not_ge hja).trans hi.1

def next (s : Finset ι) : ι := (exists_max_outside f hp hf s).choose

theorem next_notMem (s : Finset ι) : next f hp hf s ∉ s :=
  (exists_max_outside f hp hf s).choose_spec.1

theorem le_next (s : Finset ι) (i : ι) (hi : i ∉ s) : f i ≤ f (next f hp hf s) :=
  (exists_max_outside f hp hf s).choose_spec.2 i hi

def picked : ℕ → Finset ι
  | 0 => ∅
  | n + 1 => insert (next f hp hf (picked n)) (picked n)

def sequence (n : ℕ) : ι := next f hp hf (picked f hp hf n)

theorem picked_succ (n : ℕ) :
    picked f hp hf (n + 1) = insert (sequence f hp hf n) (picked f hp hf n) := by
  classical
  rfl

theorem picked_eq_image (n : ℕ) :
    picked f hp hf n = (Finset.range n).image (sequence f hp hf) := by
  classical
  induction n with
  | zero => rfl
  | succ n ih => rw [picked_succ, ih, Finset.range_add_one, Finset.image_insert]

theorem sequence_notMem (n : ℕ) : sequence f hp hf n ∉ picked f hp hf n :=
  next_notMem f hp hf _

theorem sequence_mem_picked {m n : ℕ} (h : m < n) :
    sequence f hp hf m ∈ picked f hp hf n := by
  classical
  rw [picked_eq_image]
  exact Finset.mem_image.mpr ⟨m, Finset.mem_range.mpr h, rfl⟩

theorem sequence_injective : Function.Injective (sequence f hp hf) := by
  intro m n he
  rcases lt_trichotomy m n with h | h | h
  · exact False.elim (sequence_notMem f hp hf n (he ▸ sequence_mem_picked f hp hf h))
  · exact h
  · exact False.elim (sequence_notMem f hp hf m (he.symm ▸ sequence_mem_picked f hp hf h))

theorem sequence_antitone : Antitone (fun n => f (sequence f hp hf n)) := by
  classical
  apply antitone_nat_of_succ_le
  intro n
  apply le_next f hp hf
  intro h
  apply sequence_notMem f hp hf (n + 1)
  rw [picked_succ]
  exact Finset.mem_insert_of_mem h

theorem sequence_surjective : Function.Surjective (sequence f hp hf) := by
  classical
  intro i
  by_contra h
  have hi (n : ℕ) : i ∉ picked f hp hf n := by
    rw [picked_eq_image]
    intro hm
    obtain ⟨m, _, hm⟩ := Finset.mem_image.mp hm
    exact h ⟨m, hm⟩
  have hlarge : Set.range (sequence f hp hf) ⊆ {j | f i ≤ f j} := by
    rintro j ⟨n, rfl⟩
    exact le_next f hp hf _ i (hi n)
  exact (Set.infinite_range_of_injective (sequence_injective f hp hf))
    ((hf (f i) (hp i)).subset hlarge)

def enumeration : ℕ ≃ ι :=
  Equiv.ofBijective (sequence f hp hf) ⟨sequence_injective f hp hf, sequence_surjective f hp hf⟩

theorem enumeration_antitone : Antitone (fun n => f (enumeration f hp hf n)) :=
  sequence_antitone f hp hf

end HotSpots.PositiveSpectrumSort
