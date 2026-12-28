import HotSpots.Regularity.BoundaryH2.BoundaryCoefficientNorm
import HotSpots.Regularity.DifferenceQuotients.L2CoordinateReconstruction

/-! Vector data in H1 satisfy the same quotient estimate componentwise;
the finite coordinate sum is an explicit bound for the vector L2 norm. -/
noncomputable section
set_option autoImplicit false
open MeasureTheory Set Filter

namespace HotSpots.L2Coordinates
variable {α E I : Type*} [MeasurableSpace α] (μ : Measure α)
  [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E] [Fintype I]
  (e : OrthonormalBasis I ℝ E)

theorem lift_norm_le (i : I) (f : Lp ℝ 2 μ) : ‖lift μ e i f‖ ≤ ‖f‖ := by
  simpa only [one_mul] using! L2VectorMultiplier.map_norm_le (fun _ : α => e i)
    aestronglyMeasurable_const zero_le_one (Eventually.of_forall fun _ => (e.orthonormal.norm_eq_one i).le) f

theorem norm_le_sum_coordinate (f : Lp E 2 μ) : ‖f‖ ≤ ∑ i, ‖coordinate μ e i f‖ := by
  calc
    ‖f‖ = ‖reconstruct μ e (fun i => coordinate μ e i f)‖ := congrArg norm (reconstruct_coordinate μ e f).symm
    _ ≤ ∑ i, ‖lift μ e i (coordinate μ e i f)‖ := norm_sum_le _ _
    _ ≤ _ := Finset.sum_le_sum fun i _ => lift_norm_le μ e i _

theorem size_le_sum_coordinate {f : α → E} (hf : MemLp f 2 μ) :
    L2Raw.size μ f ≤ ∑ i, L2Raw.size μ (fun x => inner ℝ (e i) (f x)) := by
  rw [L2Raw.size_eq_norm hf]
  convert norm_le_sum_coordinate μ e (hf.toLp f) using 1
  apply Finset.sum_congr rfl
  intro i _
  rw [← L2Raw.size_lp]
  apply L2Raw.size_congr
  filter_upwards [coordinate_ae μ e i (hf.toLp f), hf.coeFn_toLp] with x hx hy
  rw [hx, hy]

end HotSpots.L2Coordinates

namespace HotSpots.Rectangles
variable {n : ℕ} {s R h : ℝ}

theorem vector_raw_size_le (hs : 0 < s) (hsmall : s + |h| < R) (hh : h ≠ 0)
    {G : Space (n + 1) → Space (n + 1)} {DG : Fin (n + 1) → Space (n + 1) → Space (n + 1)}
    (hG : MemLp G 2 (volume.restrict (halfBox n R)))
    (hDG : ∀ i, HasH1Gradient (halfBox n R) (fun x => inner ℝ (EuclideanSpace.single i 1) (G x)) (DG i))
    (a : Fin (n + 1)) (ha : a ≠ Fin.last n) :
    L2Raw.size (volume.restrict (halfBox n s)) (WeakDifference.raw (EuclideanSpace.single a 1) h G) ≤
      ∑ i, L2Raw.size (volume.restrict (halfBox n R)) (DG i) := by
  have hsR : s ≤ R := by linarith [abs_nonneg h]
  have hsub : halfBox n s ⊆ halfBox n R := box_subset (halfLower_antitone hsR) (fun _ => hsR)
  have hm := WeakDifference.raw_memLp_on (EuclideanSpace.single a 1) h hsub (halfBox_shift hs hsmall a ha) hG
  apply (L2Coordinates.size_le_sum_coordinate _ (EuclideanSpace.basisFun (Fin (n + 1)) ℝ) hm).trans
  apply Finset.sum_le_sum
  intro i _
  have he : (fun x => inner ℝ (EuclideanSpace.basisFun (Fin (n + 1)) ℝ i)
      (WeakDifference.raw (EuclideanSpace.single a 1) h G x)) =
      WeakDifference.raw (EuclideanSpace.single a 1) h (fun x => inner ℝ (EuclideanSpace.single i 1) (G x)) := by
    funext x
    simp only [EuclideanSpace.basisFun_apply, WeakDifference.raw, real_inner_smul_right, inner_sub_right, smul_eq_mul]
  rw [he]
  exact halfBox_raw_size_le hs hsmall hh (hDG i) a ha

end HotSpots.Rectangles
