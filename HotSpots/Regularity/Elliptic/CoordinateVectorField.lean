import HotSpots.Regularity.BoundaryH2.L2RawFiniteSum
import HotSpots.Regularity.DifferenceQuotients.L2CoordinateReconstruction

/-! Assemble literal vector fields from finitely many scalar coordinates,
with exact coordinate identities and actual L2 membership. -/
noncomputable section
set_option autoImplicit false
open MeasureTheory Set Filter

namespace HotSpots.L2Coordinates
variable {α E I : Type*} [MeasurableSpace α] {μ : Measure α}
  [NormedAddCommGroup E] [InnerProductSpace ℝ E] [Fintype I]

def rawAssemble (e : OrthonormalBasis I ℝ E) (g : I → α → ℝ) : α → E :=
  ∑ i, fun x => g i x • e i

theorem rawAssemble_coordinate (e : OrthonormalBasis I ℝ E) (g : I → α → ℝ) (i : I) (x : α) :
    inner ℝ (e i) (rawAssemble e g x) = g i x := by
  classical
  simp only [rawAssemble, Finset.sum_apply, inner_sum, real_inner_smul_right,
    orthonormal_iff_ite.mp e.orthonormal]
  simp

theorem rawAssemble_memLp (e : OrthonormalBasis I ℝ E) {g : I → α → ℝ} (hg : ∀ i, MemLp (g i) 2 μ) :
    MemLp (rawAssemble e g) 2 μ := by
  apply L2Raw.memLp_sum Finset.univ _
  intro i _
  exact L2VectorMultiplier.memLp (fun _ : α => e i) aestronglyMeasurable_const
    (Eventually.of_forall fun _ => (e.orthonormal.norm_eq_one i).le) (hg i)

theorem coordinate_apply (e : OrthonormalBasis I ℝ E) (T : E →L[ℝ] E) (i : I) (x : E) :
    inner ℝ (e i) (T x) = ∑ j, inner ℝ (e i) (T (e j)) * inner ℝ (e j) x := by
  have he := congrArg T (e.sum_repr' x)
  simp only [map_sum, map_smul] at he
  rw [← he, inner_sum]
  apply Finset.sum_congr rfl
  intro j _
  rw [real_inner_smul_right, mul_comm]

end HotSpots.L2Coordinates

namespace HotSpots
variable {d : ℕ}

def vectorPartial (H : Fin d → Space d → Space d) (v : Space d) : Space d → Space d :=
  L2Coordinates.rawAssemble (EuclideanSpace.basisFun (Fin d) ℝ) (fun i x => inner ℝ (H i x) v)

theorem vectorPartial_coordinate (H : Fin d → Space d → Space d) (v : Space d) (i : Fin d) (x : Space d) :
    inner ℝ (EuclideanSpace.single i 1) (vectorPartial H v x) = inner ℝ (H i x) v := by
  simpa only [vectorPartial, EuclideanSpace.basisFun_apply] using
    L2Coordinates.rawAssemble_coordinate (EuclideanSpace.basisFun (Fin d) ℝ) (fun i x => inner ℝ (H i x) v) i x

theorem vectorPartial_memLp {D : Set (Space d)} {H : Fin d → Space d → Space d}
    (hH : ∀ i, MemLp (H i) 2 (volume.restrict D)) (v : Space d) :
    MemLp (vectorPartial H v) 2 (volume.restrict D) :=
  L2Coordinates.rawAssemble_memLp _ (fun i => (hH i).inner_const v)

end HotSpots
