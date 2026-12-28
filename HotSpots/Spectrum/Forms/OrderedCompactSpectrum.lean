import HotSpots.Spectrum.Forms.CompactSpectralLevels
import HotSpots.Spectrum.Forms.PositiveSpectrumSort

/-! # Ordered positive compact spectrum on an infinite-dimensional Hilbert space -/

noncomputable section
set_option autoImplicit false

namespace HotSpots.CompactSpectrum

open Filter
open scoped Topology

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]

def reindexBasis {ι κ : Type*} (b : HilbertBasis ι ℝ H) (e : κ ≃ ι) : HilbertBasis κ ℝ H :=
  HilbertBasis.mk (b.orthonormal.comp e e.injective) (by
    rw [e.surjective.range_comp b, b.dense_span])

theorem reindexBasis_apply {ι κ : Type*} (b : HilbertBasis ι ℝ H) (e : κ ≃ ι) (i : κ) :
    reindexBasis b e i = b (e i) := by
  simp only [reindexBasis, HilbertBasis.coe_mk, Function.comp_apply]

theorem index_infinite (T : H →L[ℝ] H) (hc : IsCompactOperator T)
    (hi : Function.Injective T) (hs : T.IsSymmetric) (hH : ¬ FiniteDimensional ℝ H) :
    Infinite (Index T) := by
  classical
  by_contra h
  let : Finite (Index T) := not_infinite_iff_finite.mp h
  let : Fintype (Index T) := Fintype.ofFinite _
  exact hH (basis T hc hi hs).toOrthonormalBasis.toBasis.finiteDimensional_of_finite

/-- The data below are constructed by `orderedData` from the compact operator. -/
structure OrderedData (T : H →L[ℝ] H) where
  basis : HilbertBasis ℕ ℝ H
  value : ℕ → ℝ
  eigen : ∀ n, T (basis n) = value n • basis n
  positive : ∀ n, 0 < value n
  antitone : Antitone value
  tendsto_zero : Tendsto value atTop (𝓝 0)

def orderedData (T : H →L[ℝ] H) (hc : IsCompactOperator T)
    (hi : Function.Injective T) (hs : T.IsSymmetric)
    (hp : ∀ f, 0 ≤ inner ℝ (T f) f) (hH : ¬ FiniteDimensional ℝ H) : OrderedData T := by
  letI := index_infinite T hc hi hs hH
  let e : ℕ ≃ Index T := PositiveSpectrumSort.enumeration
    (fun i : Index T => i.1) (eigenvalue_pos T hc hi hs hp)
    (fun _ hδ => finite_level T hc hi hs hδ)
  refine ⟨reindexBasis (basis T hc hi hs) e, fun n => (e n).1, ?_, ?_, ?_, ?_⟩
  · intro n
    simpa only [reindexBasis_apply] using basis_eigen T hc hi hs (e n)
  · intro n
    exact eigenvalue_pos T hc hi hs hp (e n)
  · exact PositiveSpectrumSort.enumeration_antitone _ _ _
  · exact (eigenvalue_tendsto_zero T hc hi hs hp).comp
      (e.injective.tendsto_cofinite.mono_left atTop_le_cofinite)

end HotSpots.CompactSpectrum
