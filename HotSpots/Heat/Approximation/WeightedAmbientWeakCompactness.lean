import HotSpots.Heat.Approximation.HilbertWeakSubsequence
import HotSpots.Heat.Approximation.L2CoordinateBasis
import HotSpots.Spectrum.Forms.ConvexNeumannSpectrum

/-! Weak subsequences in the actual weighted scalar/vector L2 direct sum,
using the scalar Neumann spectrum and the Euclidean coordinate basis. -/

noncomputable section
set_option autoImplicit false
open MeasureTheory Set Filter
open scoped Topology

namespace HotSpots.WeightedSobolev

variable {d : ℕ} {K : Set (Space d)} (W : Weight K)
  (hd : 0 < d) (ho : IsOpen K) (hb : Bornology.IsBounded K)
  (hc : Convex ℝ K) (hn : K.Nonempty)

def ambientBasis : HilbertBasis (ℕ ⊕ (Fin d × ℕ)) ℝ (Ambient W) :=
  HilbertWeak.productBasis (convexSpectrum W hd ho hb hc hn).basis
    (L2Coordinates.basis W.measure (EuclideanSpace.basisFun (Fin d) ℝ)
      (convexSpectrum W hd ho hb hc hn).basis)

include hd ho hb hc hn in
theorem ambient_weak_subsequence (z : ℕ → Ambient W) {C : ℝ} (hC : ∀ j, ‖z j‖ ≤ C) :
    ∃ u : Ambient W, ∃ ns : ℕ → ℕ, StrictMono ns ∧
      HilbertWeak.WeakConverges (fun j => z (ns j)) u :=
  HilbertWeak.exists_weak_subsequence (ambientBasis W hd ho hb hc hn) z hC

def scaledPair (c : ℝ) (f : ScalarL2 W) (G : VectorL2 W) : Ambient W :=
  WithLp.toLp 2 (f, c • G)

theorem scaledPair_norm_sq (c : ℝ) (f : ScalarL2 W) (G : VectorL2 W) :
    ‖scaledPair W c f G‖ ^ 2 = ‖f‖ ^ 2 + c ^ 2 * ‖G‖ ^ 2 := by
  rw [WithLp.prod_norm_sq_eq_of_L2]
  simp [scaledPair, norm_smul, mul_pow, sq_abs]

include hd ho hb hc hn in
theorem scaled_weak_subsequence (h : ℝ) (hh : 0 < h)
    (f : ℕ → ScalarL2 W) (G : ℕ → VectorL2 W) {C : ℝ} (hC : 0 ≤ C)
    (hbound : ∀ j, ‖f j‖ ^ 2 + h * ‖G j‖ ^ 2 ≤ C ^ 2) :
    ∃ u : ScalarL2 W, ∃ H : VectorL2 W, ∃ ns : ℕ → ℕ, StrictMono ns ∧
      HilbertWeak.WeakConverges (fun j => scaledPair W (Real.sqrt h) (f (ns j)) (G (ns j)))
        (scaledPair W (Real.sqrt h) u H) := by
  have hz (j : ℕ) : ‖scaledPair W (Real.sqrt h) (f j) (G j)‖ ≤ C := by
    apply (sq_le_sq₀ (norm_nonneg _) hC).mp
    rw [scaledPair_norm_sq, Real.sq_sqrt hh.le]
    exact hbound j
  obtain ⟨v, ns, hns, ht⟩ := ambient_weak_subsequence W hd ho hb hc hn
    (fun j => scaledPair W (Real.sqrt h) (f j) (G j)) hz
  refine ⟨v.fst, (Real.sqrt h)⁻¹ • v.snd, ns, hns, ?_⟩
  have he : scaledPair W (Real.sqrt h) v.fst ((Real.sqrt h)⁻¹ • v.snd) = v := by
    apply WithLp.ofLp_injective
    apply Prod.ext
    · rfl
    · change Real.sqrt h • ((Real.sqrt h)⁻¹ • v.snd) = v.snd
      rw [smul_smul, mul_inv_cancel₀ (Real.sqrt_pos.mpr hh).ne', one_smul]
  rwa [he]

end HotSpots.WeightedSobolev
