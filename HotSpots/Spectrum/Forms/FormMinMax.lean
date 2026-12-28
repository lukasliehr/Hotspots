import HotSpots.Spectrum.Forms.FormMinMaxBounds

/-! # The min–max formula, including boundedness of the finite-dimensional suprema -/

noncomputable section
set_option autoImplicit false

namespace HotSpots.Variational

open Module

variable {V H : Type*}
  [NormedAddCommGroup V] [InnerProductSpace ℝ V] [CompleteSpace V]
  [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]

def rayleigh (J : V →L[ℝ] H) (u : V) : ℝ := energy J u u / ‖J u‖ ^ 2

def rayleighValues (J : V →L[ℝ] H) (W : Submodule ℝ V) : Set ℝ :=
  rayleigh J '' {u | u ∈ W ∧ u ≠ 0}

variable (J : V →L[ℝ] H) (hi : Function.Injective J)

include hi in
omit [CompleteSpace V] [CompleteSpace H] in
theorem scalar_norm_sq_pos {u : V} (hu : u ≠ 0) : 0 < ‖J u‖ ^ 2 :=
  sq_pos_of_pos (norm_pos_iff.mpr (fun h => hu (hi (h.trans (map_zero J).symm))))

include hi in
omit [CompleteSpace V] [CompleteSpace H] in
theorem rayleighValues_bddAbove (W : Submodule ℝ V) [FiniteDimensional ℝ W] :
    BddAbove (rayleighValues J W) := by
  let A : W →ₗ[ℝ] H := J.toLinearMap.comp W.subtype
  have hA : Function.Injective A := hi.comp Subtype.val_injective
  obtain ⟨C, _, hC⟩ := A.injective_iff_antilipschitz.mp hA
  refine ⟨(C : ℝ) ^ 2, ?_⟩
  rintro r ⟨u, ⟨huW, hu0⟩, rfl⟩
  apply (div_le_iff₀ (scalar_norm_sq_pos J hi hu0)).mpr
  have hnorm := hC.le_mul_dist (⟨u, huW⟩ : W) 0
  simp only [map_zero, dist_zero_right] at hnorm
  change ‖u‖ ≤ (C : ℝ) * ‖J u‖ at hnorm
  have hs := (sq_le_sq₀ (norm_nonneg u) (by positivity : 0 ≤ (C : ℝ) * ‖J u‖)).mpr hnorm
  rw [mul_pow] at hs
  change inner ℝ u u - inner ℝ (J u) (J u) ≤ _
  rw [real_inner_self_eq_norm_sq, real_inner_self_eq_norm_sq]
  nlinarith [sq_nonneg ‖J u‖]

variable (s : CompactSpectrum.OrderedData (resolvent J))

include hi in
theorem minmax (n : ℕ) :
    formValue J s n = sInf ((fun W : Submodule ℝ V => sSup (rayleighValues J W)) ''
      {W | finrank ℝ W = n + 1}) := by
  have hLow (W : Submodule ℝ V) (hW : finrank ℝ W = n + 1) :
      formValue J s n ≤ sSup (rayleighValues J W) := by
    let : FiniteDimensional ℝ W := Module.finite_of_finrank_pos (by rw [hW]; omega)
    obtain ⟨u, huW, hu0, hu⟩ := minmax_lower_vector J s hi W n hW
    apply le_csSup_of_le (rayleighValues_bddAbove J hi W) ⟨u, ⟨huW, hu0⟩, rfl⟩
    exact (le_div_iff₀ (scalar_norm_sq_pos J hi hu0)).mpr hu
  obtain ⟨W, hW, hUpper⟩ := minmax_upper_subspace J s hi n
  have hNonempty : (rayleighValues J W).Nonempty := by
    obtain ⟨u, huW, hu0, _⟩ := minmax_lower_vector J s hi W n hW
    exact ⟨rayleigh J u, ⟨u, ⟨huW, hu0⟩, rfl⟩⟩
  have hSup : sSup (rayleighValues J W) ≤ formValue J s n := by
    apply csSup_le hNonempty
    rintro r ⟨u, ⟨huW, hu0⟩, rfl⟩
    exact (div_le_iff₀ (scalar_norm_sq_pos J hi hu0)).mpr (hUpper u huW)
  have hQnonempty : ((fun W : Submodule ℝ V => sSup (rayleighValues J W)) ''
      {W | finrank ℝ W = n + 1}).Nonempty := ⟨_, ⟨W, hW, rfl⟩⟩
  have hQbdd : BddBelow ((fun W : Submodule ℝ V => sSup (rayleighValues J W)) ''
      {W | finrank ℝ W = n + 1}) := by
    refine ⟨formValue J s n, ?_⟩
    rintro r ⟨W', hW', rfl⟩
    exact hLow W' hW'
  apply le_antisymm
  · apply le_csInf hQnonempty
    rintro r ⟨W', hW', rfl⟩
    exact hLow W' hW'
  · exact (csInf_le hQbdd ⟨W, hW, rfl⟩).trans hSup

end HotSpots.Variational
