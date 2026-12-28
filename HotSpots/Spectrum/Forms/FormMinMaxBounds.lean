import HotSpots.Spectrum.Forms.CompactFormSpectrum

/-! # The two dimension-counting inequalities behind min–max -/

noncomputable section
set_option autoImplicit false

namespace HotSpots.Variational

open Module

variable {V H : Type*}
  [NormedAddCommGroup V] [InnerProductSpace ℝ V] [CompleteSpace V]
  [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]

def initialSubspace (b : HilbertBasis ℕ ℝ V) (n : ℕ) : Submodule ℝ V :=
  Submodule.span ℝ (Set.range (fun i : Fin n => b i.val))

omit [CompleteSpace V] in
theorem initialSubspace_finrank (b : HilbertBasis ℕ ℝ V) (n : ℕ) :
    finrank ℝ (initialSubspace b n) = n := by
  convert finrank_span_eq_card
    ((b.orthonormal.comp (fun i : Fin n => i.val) Fin.val_injective).linearIndependent) using 1 <;>
    first | rfl | simp only [Fintype.card_fin]

omit [CompleteSpace V] in
theorem initialSubspace_inner_zero (b : HilbertBasis ℕ ℝ V) (n : ℕ)
    {u : V} (hu : u ∈ initialSubspace b n) (j : ℕ) (hj : n ≤ j) : inner ℝ u (b j) = 0 := by
  have hle : initialSubspace b n ≤ (innerSL ℝ (b j)).ker := by
    apply Submodule.span_le.mpr
    rintro x ⟨i, rfl⟩
    change inner ℝ (b j) (b i.val) = 0
    exact b.orthonormal.inner_eq_zero (by have := i.isLt; omega)
  have hz := hle hu
  change inner ℝ (b j) u = 0 at hz
  simpa only [real_inner_comm u (b j)] using hz

variable (J : V →L[ℝ] H) (s : CompactSpectrum.OrderedData (resolvent J))
  (hi : Function.Injective J)

def firstFormSubspace (n : ℕ) : Submodule ℝ V :=
  initialSubspace (formBasis J s.basis s.value s.positive s.eigen hi) (n + 1)

theorem firstFormSubspace_finrank (n : ℕ) : finrank ℝ (firstFormSubspace J s hi n) = n + 1 :=
  initialSubspace_finrank _ _

theorem firstFormSubspace_coefficient_zero (n : ℕ) {u : V}
    (hu : u ∈ firstFormSubspace J s hi n) (j : ℕ) (hj : n < j) :
    inner ℝ (J u) (s.basis j) = 0 := by
  have hz := initialSubspace_inner_zero
    (formBasis J s.basis s.value s.positive s.eigen hi) (n + 1) hu j (by omega)
  rw [formBasis_coefficient] at hz
  exact (mul_eq_zero.mp hz).resolve_left (inv_ne_zero (Real.sqrt_pos.mpr (s.positive j)).ne')

theorem firstFormSubspace_energy_le (n : ℕ) {u : V} (hu : u ∈ firstFormSubspace J s hi n) :
    energy J u u ≤ formValue J s n * ‖J u‖ ^ 2 := by
  have hl := energy_series J s hi u
  have hr := (scalar_norm_series J s u).mul_left (formValue J s n)
  rw [← hl.tsum_eq, ← hr.tsum_eq]
  apply Summable.tsum_le_tsum _ hl.summable hr.summable
  intro j
  by_cases hj : j ≤ n
  · exact mul_le_mul_of_nonneg_right (formValue_monotone J s hj) (sq_nonneg _)
  · rw [firstFormSubspace_coefficient_zero J s hi n hu j (lt_of_not_ge hj), zero_pow (by decide), mul_zero, mul_zero]

include hi in
theorem energy_ge_of_coefficients_zero (n : ℕ) (u : V)
    (hu : ∀ i, i < n → inner ℝ (J u) (s.basis i) = 0) :
    formValue J s n * ‖J u‖ ^ 2 ≤ energy J u u := by
  have hl := (scalar_norm_series J s u).mul_left (formValue J s n)
  have hr := energy_series J s hi u
  rw [← hl.tsum_eq, ← hr.tsum_eq]
  apply Summable.tsum_le_tsum _ hl.summable hr.summable
  intro j
  by_cases hj : n ≤ j
  · exact mul_le_mul_of_nonneg_right (formValue_monotone J s hj) (sq_nonneg _)
  · rw [hu j (lt_of_not_ge hj), zero_pow (by decide), mul_zero, mul_zero]

theorem exists_nonzero_coefficients_zero (W : Submodule ℝ V) (n : ℕ)
    (hW : finrank ℝ W = n + 1) :
    ∃ u : V, u ∈ W ∧ u ≠ 0 ∧ ∀ i, i < n → inner ℝ (J u) (s.basis i) = 0 := by
  let A : W →ₗ[ℝ] (Fin n → ℝ) := LinearMap.pi (fun i =>
    (innerSL ℝ (s.basis i.val)).toLinearMap.comp (J.toLinearMap.comp W.subtype))
  have hA : ¬ Function.Injective A := by
    intro hinj
    have h := LinearMap.finrank_le_finrank_of_injective hinj
    rw [hW, finrank_fintype_fun_eq_card, Fintype.card_fin] at h
    omega
  have hk : A.ker ≠ ⊥ := fun h => hA (LinearMap.ker_eq_bot.mp h)
  obtain ⟨u, hu, hu0⟩ := A.ker.ne_bot_iff.mp hk
  refine ⟨u, u.property, fun h => hu0 (Subtype.ext h), ?_⟩
  intro i hi'
  have hz := congrFun (LinearMap.mem_ker.mp hu) ⟨i, hi'⟩
  change inner ℝ (s.basis i) (J u) = 0 at hz
  simpa only [real_inner_comm (J u) (s.basis i)] using hz

include hi in
theorem minmax_upper_subspace (n : ℕ) :
    ∃ W : Submodule ℝ V, finrank ℝ W = n + 1 ∧
      ∀ u ∈ W, energy J u u ≤ formValue J s n * ‖J u‖ ^ 2 :=
  ⟨firstFormSubspace J s hi n, firstFormSubspace_finrank J s hi n,
    fun _ hu => firstFormSubspace_energy_le J s hi n hu⟩

include hi in
theorem minmax_lower_vector (W : Submodule ℝ V) (n : ℕ) (hW : finrank ℝ W = n + 1) :
    ∃ u : V, u ∈ W ∧ u ≠ 0 ∧ formValue J s n * ‖J u‖ ^ 2 ≤ energy J u u := by
  obtain ⟨u, hu, hu0, hcoeff⟩ := exists_nonzero_coefficients_zero J s W n hW
  exact ⟨u, hu, hu0, energy_ge_of_coefficients_zero J s hi n u hcoeff⟩

end HotSpots.Variational
