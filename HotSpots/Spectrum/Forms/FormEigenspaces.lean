import HotSpots.Spectrum.Forms.FormSpectralClassification

/-! # Finite-dimensional eigenspaces of the actual variational form -/

noncomputable section
set_option autoImplicit false

namespace HotSpots.Variational

variable {V H : Type*}
  [NormedAddCommGroup V] [InnerProductSpace ℝ V] [CompleteSpace V]
  [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]

def formEigenspace (J : V →L[ℝ] H) (μ : ℝ) : Submodule ℝ V :=
  (ContinuousLinearMap.id ℝ V - (1 + μ) • (lift J).comp J).ker

theorem mem_formEigenspace (J : V →L[ℝ] H) (μ : ℝ) (u : V) :
    u ∈ formEigenspace J μ ↔ ∀ v : V, energy J u v = μ * inner ℝ (J u) (J v) := by
  change (u - (1 + μ) • lift J (J u) = 0) ↔ _
  constructor
  · intro h v
    have hv := congrArg (fun z : V => inner ℝ z v) h
    rw [inner_sub_left, real_inner_smul_left, lift_variational, inner_zero_left] at hv
    unfold energy
    linarith
  · intro h
    apply ext_inner_right ℝ
    intro v
    rw [inner_sub_left, real_inner_smul_left, lift_variational, inner_zero_left]
    have hv := h v
    unfold energy at hv
    linarith

theorem formEigenspace_eq_operator (J : V →L[ℝ] H) (μ : ℝ) (hμ : 1 + μ ≠ 0) :
    formEigenspace J μ = Module.End.eigenspace ((lift J).comp J).toLinearMap (1 + μ)⁻¹ := by
  ext u
  change (u - (1 + μ) • lift J (J u) = 0) ↔ _
  rw [Module.End.mem_eigenspace_iff]
  change (u - (1 + μ) • lift J (J u) = 0) ↔ lift J (J u) = (1 + μ)⁻¹ • u
  constructor
  · intro h
    have hs := congrArg (fun z : V => (1 + μ)⁻¹ • z) (sub_eq_zero.mp h)
    simpa only [smul_smul, inv_mul_cancel₀ hμ, one_smul] using hs.symm
  · intro h
    rw [h, smul_smul, mul_inv_cancel₀ hμ, one_smul, sub_self]

theorem formEigenspace_finiteDimensional (J : V →L[ℝ] H) (hc : IsCompactOperator J) (μ : ℝ) :
    FiniteDimensional ℝ (formEigenspace J μ) := by
  by_cases hμ : 1 + μ = 0
  · have hzero : formEigenspace J μ = ⊥ := by
      ext u
      change (u - (1 + μ) • lift J (J u) = 0) ↔ u = 0
      simp only [hμ, zero_smul, sub_zero]
    rw [hzero]
    infer_instance
  · rw [formEigenspace_eq_operator J μ hμ]
    exact ContinuousLinearMap.finite_dimensional_eigenspace (hc.clm_comp (lift J))
      ((1 + μ)⁻¹) (inv_ne_zero hμ)

theorem formEigenspace_finrank_le_one (J : V →L[ℝ] H) (hi : Function.Injective J) (μ : ℝ)
    (hs : ∀ u v : V, IsEigenfunction J μ u → IsEigenfunction J μ v → ∃ r : ℝ, v = r • u) :
    Module.finrank ℝ (formEigenspace J μ) ≤ 1 := by
  classical
  have heigen (u : formEigenspace J μ) (hu : u ≠ 0) : IsEigenfunction J μ u.val := by
    refine ⟨?_, (mem_formEigenspace J μ u.val).mp u.property⟩
    intro hz
    apply hu
    apply Subtype.ext
    exact hi (hz.trans (map_zero J).symm)
  by_cases hne : ∃ u : formEigenspace J μ, u ≠ 0
  · obtain ⟨u, hu⟩ := hne
    apply finrank_le_one u
    intro v
    by_cases hv : v = 0
    · exact ⟨0, by rw [zero_smul, hv]⟩
    · obtain ⟨r, hr⟩ := hs u.val v.val (heigen u hu) (heigen v hv)
      exact ⟨r, Subtype.ext hr.symm⟩
  · apply finrank_le_one (0 : formEigenspace J μ)
    intro v
    have hv : v = 0 := not_not.mp (fun hn => hne ⟨v, hn⟩)
    exact ⟨0, by rw [zero_smul, hv]⟩

end HotSpots.Variational
