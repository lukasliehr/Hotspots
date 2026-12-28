import HotSpots.Spectrum.Forms.FormEigenspaces

/-! An involution preserving a one-dimensional actual eigenspace acts by one of the two signs. -/

noncomputable section
set_option autoImplicit false

namespace HotSpots.Variational

variable {V H : Type*}
  [NormedAddCommGroup V] [InnerProductSpace ℝ V] [CompleteSpace V]
  [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]

omit [CompleteSpace H] in
theorem odd_unit_not_fixed (R : H →L[ℝ] H) {f : H} (hn : ‖f‖ = 1) (ho : R f = -f) :
    R f ≠ f ∧ R (-f) ≠ -f := by
  constructor
  · intro he
    rw [ho] at he
    have h := congrArg (fun v => inner ℝ f v) he
    norm_num [inner_neg_right, real_inner_self_eq_norm_sq, hn] at h
  · intro he
    rw [map_neg, ho, neg_neg] at he
    have h := congrArg (fun v => inner ℝ f v) he
    norm_num [inner_neg_right, real_inner_self_eq_norm_sq, hn] at h

theorem simple_involution_parity (J : V →L[ℝ] H) (R : V →L[ℝ] V)
    (hinv : ∀ v, R (R v) = v) {μ : ℝ} {u : V}
    (hdim : Module.finrank ℝ (formEigenspace J μ) = 1)
    (hu : IsEigenfunction J μ u) (hRu : IsEigenfunction J μ (R u)) : R u = u ∨ R u = -u := by
  let u' : formEigenspace J μ := ⟨u, (mem_formEigenspace J μ u).mpr hu.2⟩
  let Ru' : formEigenspace J μ := ⟨R u, (mem_formEigenspace J μ (R u)).mpr hRu.2⟩
  have hu' : u' ≠ 0 := by
    intro h
    have hz : u = 0 := congrArg Subtype.val h
    exact hu.1 (by rw [hz, map_zero])
  obtain ⟨c, hc⟩ := exists_smul_eq_of_finrank_eq_one hdim hu' Ru'
  have heq : R u = c • u := (congrArg Subtype.val hc).symm
  have htw := congrArg R heq
  rw [hinv, map_smul, heq, smul_smul] at htw
  have hinner := congrArg (fun v => inner ℝ (J u) (J v)) htw
  rw [map_smul, real_inner_smul_right, real_inner_self_eq_norm_sq] at hinner
  have hc2 : c * c = 1 := (mul_right_cancel₀ (pow_ne_zero 2 (norm_ne_zero_iff.mpr hu.1)))
    (by simpa only [one_mul] using hinner.symm)
  have hsplit : (c - 1) * (c + 1) = 0 := by nlinarith only [hc2]
  rcases mul_eq_zero.mp hsplit with h | h
  · have hc1 : c = 1 := by linarith
    exact Or.inl (by simpa only [hc1, one_smul] using heq)
  · have hcn : c = -1 := by linarith
    exact Or.inr (by simpa only [hcn, neg_one_smul] using heq)

end HotSpots.Variational
