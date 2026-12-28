import HotSpots.Spectrum.Forms.FormEigenspaces

/-! A simple, attained eigenvalue of a compact form has an eigenspace of
dimension exactly one, rather than merely at most one. -/

noncomputable section
set_option autoImplicit false

namespace HotSpots.Variational

variable {V H : Type*}
  [NormedAddCommGroup V] [InnerProductSpace ℝ V] [CompleteSpace V]
  [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]

theorem formEigenspace_finrank_eq_one (J : V →L[ℝ] H) (hi : Function.Injective J)
    (hc : IsCompactOperator J) (μ : ℝ)
    (hs : ∀ u v : V, IsEigenfunction J μ u → IsEigenfunction J μ v → ∃ r : ℝ, v = r • u)
    (he : ∃ u : V, IsEigenfunction J μ u) : Module.finrank ℝ (formEigenspace J μ) = 1 := by
  let := formEigenspace_finiteDimensional J hc μ
  have hle := formEigenspace_finrank_le_one J hi μ hs
  obtain ⟨u, hu⟩ := he
  have hm : u ∈ formEigenspace J μ := (mem_formEigenspace J μ u).mpr hu.2
  have hn : (⟨u, hm⟩ : formEigenspace J μ) ≠ 0 := by
    intro hz
    have hu0 : u = 0 := congrArg Subtype.val hz
    exact hu.1 (by rw [hu0, map_zero])
  have hp : 0 < Module.finrank ℝ (formEigenspace J μ) :=
    Module.finrank_pos_iff_exists_ne_zero.mpr ⟨⟨u, hm⟩, hn⟩
  omega

end HotSpots.Variational
