import HotSpots.Definitions

/-! The union of Hilbert bases in two orthogonal factors is a Hilbert basis. -/

noncomputable section
set_option autoImplicit false
open Set

namespace HotSpots.HilbertWeak

variable {E F I J : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [NormedAddCommGroup F] [InnerProductSpace ℝ F] [CompleteSpace E] [CompleteSpace F]

theorem eq_zero_of_basis_inner (b : HilbertBasis I ℝ E) (x : E)
    (h : ∀ i, inner ℝ (b i) x = 0) : x = 0 := by
  apply (inner_self_eq_zero (𝕜 := ℝ)).mp
  rw [← b.tsum_inner_mul_inner x x]
  simp only [h, mul_zero, tsum_zero]

def productFamily (b : HilbertBasis I ℝ E) (c : HilbertBasis J ℝ F) :
    I ⊕ J → WithLp 2 (E × F) :=
  Sum.elim (fun i => WithLp.toLp 2 (b i, 0)) (fun j => WithLp.toLp 2 (0, c j))

theorem productFamily_orthonormal (b : HilbertBasis I ℝ E) (c : HilbertBasis J ℝ F) :
    Orthonormal ℝ (productFamily b c) := by
  classical
  apply orthonormal_iff_ite.mpr
  intro i j
  cases i <;> cases j <;>
    simp [productFamily, WithLp.prod_inner_apply,
      orthonormal_iff_ite.mp b.orthonormal, orthonormal_iff_ite.mp c.orthonormal]

theorem productFamily_complete (b : HilbertBasis I ℝ E) (c : HilbertBasis J ℝ F) :
    (Submodule.span ℝ (range (productFamily b c)))ᗮ = ⊥ := by
  apply le_antisymm ?_ bot_le
  intro x hx
  have hb (i : I) : inner ℝ (b i) (WithLp.ofLp x).1 = 0 := by
    have h := (Submodule.mem_orthogonal _ _).mp hx _
      (Submodule.subset_span (mem_range_self (Sum.inl i)))
    simpa [productFamily, WithLp.prod_inner_apply] using h
  have hc (j : J) : inner ℝ (c j) (WithLp.ofLp x).2 = 0 := by
    have h := (Submodule.mem_orthogonal _ _).mp hx _
      (Submodule.subset_span (mem_range_self (Sum.inr j)))
    simpa [productFamily, WithLp.prod_inner_apply] using h
  have h1 := eq_zero_of_basis_inner b _ hb
  have h2 := eq_zero_of_basis_inner c _ hc
  change x = 0
  apply WithLp.ofLp_injective
  exact Prod.ext h1 h2

def productBasis (b : HilbertBasis I ℝ E) (c : HilbertBasis J ℝ F) :
    HilbertBasis (I ⊕ J) ℝ (WithLp 2 (E × F)) :=
  HilbertBasis.mkOfOrthogonalEqBot (productFamily_orthonormal b c) (productFamily_complete b c)

end HotSpots.HilbertWeak
