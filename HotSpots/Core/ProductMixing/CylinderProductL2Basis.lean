import HotSpots.Core.ProductMixing.L2ProductBasis
import HotSpots.Core.Normalization.ProductProbabilityWeight

/-! Transport the countable product basis to the actual weighted Euclidean
cylinder through the exact product-coordinate measure equivalence. -/

noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 800000
open MeasureTheory Set Filter

namespace HotSpots.ProductCylinderWeight

open WeightedSobolev

variable {n : ℕ} {A : ℝ} {B : Set (Space n)}
  (WI : Weight (Interval.domain A)) (WB : Weight B)
  [IsProbabilityMeasure WI.measure] [IsProbabilityMeasure WB.measure]

def basisFamily (b : HilbertBasis ℕ ℝ (ScalarL2 WI))
    (c : HilbertBasis ℕ ℝ (ScalarL2 WB)) :
    ℕ × ℕ → ScalarL2 (productWeight WI WB) :=
  fun ij => l2Equiv WI WB (L2Product.product WI.measure WB.measure (b ij.1) (c ij.2))

theorem basisFamily_orthonormal (b : HilbertBasis ℕ ℝ (ScalarL2 WI))
    (c : HilbertBasis ℕ ℝ (ScalarL2 WB)) :
    Orthonormal ℝ (basisFamily WI WB b c) := by
  apply orthonormal_iff_ite.mpr
  intro i j
  change inner ℝ (l2Equiv WI WB (L2Product.product WI.measure WB.measure (b i.1) (c i.2)))
    (l2Equiv WI WB (L2Product.product WI.measure WB.measure (b j.1) (c j.2))) = _
  rw [(l2Equiv WI WB).inner_map_map, L2Product.product_inner,
    orthonormal_iff_ite.mp b.orthonormal, orthonormal_iff_ite.mp c.orthonormal]
  by_cases h₁ : i.1 = j.1 <;> by_cases h₂ : i.2 = j.2 <;>
    simp [h₁, h₂, Prod.ext_iff]

theorem basisFamily_complete (b : HilbertBasis ℕ ℝ (ScalarL2 WI))
    (c : HilbertBasis ℕ ℝ (ScalarL2 WB)) :
    (Submodule.span ℝ (range (basisFamily WI WB b c)))ᗮ = ⊥ := by
  apply le_antisymm ?_ bot_le
  intro F hF
  have hzero : (l2Equiv WI WB).symm F = 0 := by
    apply HilbertWeak.eq_zero_of_basis_inner (L2Product.basis WI.measure WB.measure b c)
    rintro ⟨i, j⟩
    have horth := (Submodule.mem_orthogonal _ _).mp hF _
      (Submodule.subset_span (mem_range_self (i, j)))
    change inner ℝ (basisFamily WI WB b c (i, j)) F = 0 at horth
    have hm := (l2Equiv WI WB).inner_map_map
      (L2Product.basis WI.measure WB.measure b c (i, j)) ((l2Equiv WI WB).symm F)
    rw [(l2Equiv WI WB).apply_symm_apply] at hm
    rw [← hm]
    simpa only [basisFamily, L2Product.basis_apply] using horth
  have := congrArg (l2Equiv WI WB) hzero
  simpa using this

def productBasis (b : HilbertBasis ℕ ℝ (ScalarL2 WI))
    (c : HilbertBasis ℕ ℝ (ScalarL2 WB)) :
    HilbertBasis (ℕ × ℕ) ℝ (ScalarL2 (productWeight WI WB)) :=
  HilbertBasis.mkOfOrthogonalEqBot (basisFamily_orthonormal WI WB b c)
    (basisFamily_complete WI WB b c)

@[simp] theorem productBasis_apply (b : HilbertBasis ℕ ℝ (ScalarL2 WI))
    (c : HilbertBasis ℕ ℝ (ScalarL2 WB)) (i j : ℕ) :
    productBasis WI WB b c (i, j) =
      l2Equiv WI WB (L2Product.product WI.measure WB.measure (b i) (c j)) := by
  change HilbertBasis.mkOfOrthogonalEqBot (basisFamily_orthonormal WI WB b c)
    (basisFamily_complete WI WB b c) (i, j) = _
  rw [show ⇑(HilbertBasis.mkOfOrthogonalEqBot (basisFamily_orthonormal WI WB b c)
      (basisFamily_complete WI WB b c)) = basisFamily WI WB b c from
    HilbertBasis.coe_mkOfOrthogonalEqBot _ _]
  rfl

theorem productBasis_ae (b : HilbertBasis ℕ ℝ (ScalarL2 WI))
    (c : HilbertBasis ℕ ℝ (ScalarL2 WB)) (i j : ℕ) :
    productBasis WI WB b c (i, j) =ᵐ[(productWeight WI WB).measure]
      (fun z => b i (coordinate n z).1 * c j (coordinate n z).2) := by
  rw [productBasis_apply]
  have h₁ := l2Equiv_ae WI WB
    (L2Product.product WI.measure WB.measure (b i) (c j))
  have h₂ := (coordinate_weighted WI WB).quasiMeasurePreserving.ae_eq
    (L2Product.product_ae WI.measure WB.measure (b i) (c j))
  filter_upwards [h₁, h₂] with z hz hprod
  simpa only [Function.comp_apply] using hz.trans hprod

end HotSpots.ProductCylinderWeight
