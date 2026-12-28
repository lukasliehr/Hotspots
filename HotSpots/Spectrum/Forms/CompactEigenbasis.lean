import HotSpots.Spectrum.Forms.VariationalResolvent

/-!
# An eigenbasis constructed from compact self-adjoint spectral theory

The index type initially remembers each eigenvalue and a basis vector in its
finite-dimensional eigenspace. No ordered spectral data are assumed.
-/

noncomputable section
set_option autoImplicit false

namespace HotSpots.CompactSpectrum

open Module

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]

omit [CompleteSpace H] in
theorem eigenspace_zero (T : H →L[ℝ] H) (hi : Function.Injective T) :
    End.eigenspace T.toLinearMap 0 = ⊥ := by
  apply le_antisymm _ bot_le
  intro x hx
  change x = 0
  apply hi
  have he := End.mem_eigenspace_iff.mp hx
  change T x = (0 : ℝ) • x at he
  simpa only [map_zero, zero_smul] using he

theorem eigenspace_finiteDimensional (T : H →L[ℝ] H)
    (hc : IsCompactOperator T) (hi : Function.Injective T) (τ : ℝ) :
    FiniteDimensional ℝ (End.eigenspace T.toLinearMap τ) := by
  by_cases hτ : τ = 0
  · subst τ
    rw [eigenspace_zero T hi]
    infer_instance
  · exact ContinuousLinearMap.finite_dimensional_eigenspace hc τ hτ

def Index (T : H →L[ℝ] H) := Σ τ : ℝ, Fin (finrank ℝ (End.eigenspace T.toLinearMap τ))

def eigenspaceBasis (T : H →L[ℝ] H) (hc : IsCompactOperator T)
    (hi : Function.Injective T) (τ : ℝ) :
    OrthonormalBasis (Fin (finrank ℝ (End.eigenspace T.toLinearMap τ))) ℝ
      (End.eigenspace T.toLinearMap τ) := by
  letI := eigenspace_finiteDimensional T hc hi τ
  exact stdOrthonormalBasis ℝ (End.eigenspace T.toLinearMap τ)

def vector (T : H →L[ℝ] H) (hc : IsCompactOperator T)
    (hi : Function.Injective T) (i : Index T) : H :=
  eigenspaceBasis T hc hi i.1 i.2

theorem vector_eigen (T : H →L[ℝ] H) (hc : IsCompactOperator T)
    (hi : Function.Injective T) (i : Index T) : T (vector T hc hi i) = i.1 • vector T hc hi i :=
  End.mem_eigenspace_iff.mp (eigenspaceBasis T hc hi i.1 i.2).property

theorem vector_orthonormal (T : H →L[ℝ] H) (hc : IsCompactOperator T)
    (hi : Function.Injective T) (hs : T.IsSymmetric) : Orthonormal ℝ (vector T hc hi) :=
  hs.orthogonalFamily_eigenspaces.orthonormal_sigma_orthonormal
    (fun τ => (eigenspaceBasis T hc hi τ).orthonormal)

theorem span_vector (T : H →L[ℝ] H) (hc : IsCompactOperator T)
    (hi : Function.Injective T) :
    Submodule.span ℝ (Set.range (vector T hc hi)) = ⨆ τ, End.eigenspace T.toLinearMap τ := by
  apply le_antisymm
  · apply Submodule.span_le.mpr
    rintro x ⟨i, rfl⟩
    exact (le_iSup (fun τ => End.eigenspace T.toLinearMap τ) i.1)
      (eigenspaceBasis T hc hi i.1 i.2).property
  · apply iSup_le
    intro τ x hx
    let b := eigenspaceBasis T hc hi τ
    have he := congrArg (fun v : End.eigenspace T.toLinearMap τ => (v : H)) (b.sum_repr ⟨x, hx⟩)
    change (↑(∑ i, b.repr ⟨x, hx⟩ i • b i) : H) = x at he
    rw [← he]
    simp only [Submodule.coe_sum, SetLike.val_smul]
    apply Submodule.sum_mem
    intro i _
    apply Submodule.smul_mem
    exact Submodule.subset_span ⟨⟨τ, i⟩, rfl⟩

def basis (T : H →L[ℝ] H) (hc : IsCompactOperator T)
    (hi : Function.Injective T) (hs : T.IsSymmetric) : HilbertBasis (Index T) ℝ H :=
  HilbertBasis.mkOfOrthogonalEqBot (vector_orthonormal T hc hi hs) (by
    rw [span_vector]
    exact ContinuousLinearMap.orthogonalComplement_iSup_eigenspaces_eq_bot hc hs)

theorem basis_apply (T : H →L[ℝ] H) (hc : IsCompactOperator T)
    (hi : Function.Injective T) (hs : T.IsSymmetric) (i : Index T) :
    basis T hc hi hs i = vector T hc hi i := by
  simp only [basis, HilbertBasis.coe_mkOfOrthogonalEqBot]

theorem basis_eigen (T : H →L[ℝ] H) (hc : IsCompactOperator T)
    (hi : Function.Injective T) (hs : T.IsSymmetric) (i : Index T) :
    T (basis T hc hi hs i) = i.1 • basis T hc hi hs i := by
  simpa only [basis_apply] using vector_eigen T hc hi i

theorem eigenvalue_ne_zero (T : H →L[ℝ] H) (hc : IsCompactOperator T)
    (hi : Function.Injective T) (hs : T.IsSymmetric) (i : Index T) : i.1 ≠ 0 := by
  intro h
  have he := basis_eigen T hc hi hs i
  rw [h, zero_smul] at he
  have hz : basis T hc hi hs i = 0 := hi (he.trans (map_zero T).symm)
  have hn := (basis T hc hi hs).orthonormal.norm_eq_one i
  simp only [hz, norm_zero] at hn
  norm_num at hn

theorem eigenvalue_pos (T : H →L[ℝ] H) (hc : IsCompactOperator T)
    (hi : Function.Injective T) (hs : T.IsSymmetric)
    (hp : ∀ f, 0 ≤ inner ℝ (T f) f) (i : Index T) : 0 < i.1 := by
  have hn := hp (basis T hc hi hs i)
  rw [basis_eigen, real_inner_smul_left, real_inner_self_eq_norm_sq,
    (basis T hc hi hs).orthonormal.norm_eq_one, one_pow, mul_one] at hn
  exact lt_of_le_of_ne hn (eigenvalue_ne_zero T hc hi hs i).symm

end HotSpots.CompactSpectrum
