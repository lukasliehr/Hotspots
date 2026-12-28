import HotSpots.Regularity.BoundaryH2.VectorRawDifferenceBound
import HotSpots.Regularity.BoundaryH2.InteriorCoefficientNorm

/-! Actual H1 vector quotient bounds on full boxes in every coordinate. -/
noncomputable section
set_option autoImplicit false
open MeasureTheory Set Filter

namespace HotSpots.Rectangles
variable {n : ℕ} {s R h : ℝ}

theorem interior_vector_raw_size_le (hs : 0 < s) (hsmall : s + |h| < R) (hh : h ≠ 0)
    {G : Space (n + 1) → Space (n + 1)} {DG : Fin (n + 1) → Space (n + 1) → Space (n + 1)}
    (hG : MemLp G 2 (volume.restrict (interiorBox n R)))
    (hDG : ∀ i, HasH1Gradient (interiorBox n R) (fun x => inner ℝ (EuclideanSpace.single i 1) (G x)) (DG i))
    (a : Fin (n + 1)) :
    L2Raw.size (volume.restrict (interiorBox n s)) (WeakDifference.raw (EuclideanSpace.single a 1) h G) ≤
      ∑ i, L2Raw.size (volume.restrict (interiorBox n R)) (DG i) := by
  have hsR : s ≤ R := by linarith [abs_nonneg h]
  have hsub : interiorBox n s ⊆ interiorBox n R := box_subset (interiorLower_antitone hsR) (fun _ => hsR)
  have hm := WeakDifference.raw_memLp_on (EuclideanSpace.single a 1) h hsub (interiorBox_shift hs hsmall a) hG
  apply (L2Coordinates.size_le_sum_coordinate _ (EuclideanSpace.basisFun (Fin (n + 1)) ℝ) hm).trans
  apply Finset.sum_le_sum
  intro i _
  have he : (fun x => inner ℝ (EuclideanSpace.basisFun (Fin (n + 1)) ℝ i)
      (WeakDifference.raw (EuclideanSpace.single a 1) h G x)) =
      WeakDifference.raw (EuclideanSpace.single a 1) h (fun x => inner ℝ (EuclideanSpace.single i 1) (G x)) := by
    funext x
    simp only [EuclideanSpace.basisFun_apply, WeakDifference.raw, real_inner_smul_right, inner_sub_right, smul_eq_mul]
  rw [he]
  exact fullBox_raw_size_le hs hsmall hh (hDG i) a

end HotSpots.Rectangles
