import HotSpots.Regularity.BoundaryH2.WeakPartialLinear
import HotSpots.Regularity.BoundaryH2.L2RawFiniteSum

/-! A distributional divergence equation and all but one coordinate
derivative construct the remaining derivative. Empty sums cover dimension one. -/
noncomputable section
set_option autoImplicit false
open MeasureTheory Set Filter

namespace HotSpots.WeakDivergence
variable {d : ℕ} {D : Set (Space d)}

theorem isolate (k : Fin d) (W g : Fin d → Space d → ℝ) (q : Space d → ℝ)
    (hW : ∀ i, MemLp (W i) 2 (volume.restrict D)) (hq : MemLp q 2 (volume.restrict D))
    (hg : ∀ i, i ≠ k → HasWeakPartial D (EuclideanSpace.single i 1) (W i) (g i))
    (heq : ∀ φ : Sobolev.Test D,
      (∑ i, ∫ x in D, W i x * fderiv ℝ φ x (EuclideanSpace.single i 1)) = -(∫ x in D, q x * φ x)) :
    HasWeakPartial D (EuclideanSpace.single k 1) (W k) (q - ∑ i ∈ Finset.univ.erase k, g i) := by
  classical
  let S := Finset.univ.erase k
  have hgs : ∀ i ∈ S, MemLp (g i) 2 (volume.restrict D) := fun i hi =>
    (hg i (Finset.mem_erase.mp hi).1).2.1
  have hsum := L2Raw.memLp_sum S g hgs
  refine ⟨hW k, hq.sub hsum, ?_⟩
  intro φ
  have ht := test_memLp (K := D) φ.smooth φ.compact
  have hsumint : (∫ x in D, (∑ i ∈ S, g i) x * φ x) = ∑ i ∈ S, ∫ x in D, g i x * φ x := by
    calc
      _ = ∫ x in D, ∑ i ∈ S, g i x * φ x := by
        apply integral_congr_ae
        exact Eventually.of_forall fun x => by simp only [Finset.sum_apply, Finset.sum_mul]
      _ = _ := integral_finsetSum S (fun i hi => (hgs i hi).integrable_mul ht)
  have hpartials : (∑ i ∈ S, ∫ x in D, W i x * fderiv ℝ φ x (EuclideanSpace.single i 1)) =
      -(∑ i ∈ S, ∫ x in D, g i x * φ x) := by
    calc
      _ = ∑ i ∈ S, -(∫ x in D, g i x * φ x) := by
        apply Finset.sum_congr rfl
        intro i hi
        exact (hg i (Finset.mem_erase.mp hi).1).2.2 φ
      _ = _ := Finset.sum_neg_distrib _
  have hall := heq φ
  have herase := Finset.add_sum_erase Finset.univ
    (fun i => ∫ x in D, W i x * fderiv ℝ φ x (EuclideanSpace.single i 1)) (Finset.mem_univ k)
  change (∫ x in D, W k x * fderiv ℝ φ x (EuclideanSpace.single k 1)) +
    (∑ i ∈ S, ∫ x in D, W i x * fderiv ℝ φ x (EuclideanSpace.single i 1)) = _ at herase
  rw [hpartials, ← hsumint] at herase
  have hsub := integral_sub (hq.integrable_mul ht) (hsum.integrable_mul ht)
  simp only [Pi.mul_apply] at hsub
  simp only [Pi.sub_apply, sub_mul]
  rw [hsub]
  linarith

end HotSpots.WeakDivergence
