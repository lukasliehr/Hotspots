import HotSpots.Regularity.SmoothHeat.ClassicalRectangleGreen
import HotSpots.Regularity.SmoothHeat.ClassicalDivergence
import HotSpots.Regularity.DifferenceQuotients.CoordinateBoxes

/-! The physical-face term is the only boundary contribution when a
classical flux is tested inside a full chart box. -/
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 800000
open MeasureTheory Set Filter
open scoped ContDiff

namespace HotSpots.Rectangles
variable {n : ℕ} {R : ℝ}

def physicalFace (n : ℕ) (y : Space n) : Space (n + 1) :=
  coordinateSwap (Fin.last n) (Cylinder.point n (0, y))

theorem physicalFace_continuous (n : ℕ) : Continuous (physicalFace n) :=
  (coordinateSwap (Fin.last n)).continuous.comp
    ((Cylinder.point n).continuous.comp (continuous_const.prodMk continuous_id))

theorem transverseLower_half_last :
    transverseLower (Fin.last n) (halfLower n R) = fun _ => -R := by
  funext i
  have hi : Equiv.swap (0 : Fin (n + 1)) (Fin.last n) i.succ ≠ Fin.last n := by
    intro he
    have h := congrArg (Equiv.swap (0 : Fin (n + 1)) (Fin.last n)) he
    simp only [Equiv.swap_apply_self, Equiv.swap_apply_right] at h
    exact Fin.succ_ne_zero i h
  simp only [transverseLower, halfLower, if_neg hi]

theorem facePoint_half_last (y : Space n) :
    facePoint (Fin.last n) (halfLower n R) 0 y = physicalFace n y := by
  simp [facePoint, chart_apply, halfLower, physicalFace]

theorem fullBox_test_face_zero (φ : Sobolev.Test (fullBox (n + 1) R))
    (x : Space (n + 1)) (i : Fin (n + 1)) (hx : x i = R ∨ x i = -R) : φ x = 0 := by
  apply image_eq_zero_of_notMem_tsupport
  intro hs
  have h : -R < x i ∧ x i < R := φ.supported hs i
  rcases hx with hx | hx <;> linarith

theorem halfBox_coordinate_green (hR : 0 < R)
    {f : Space (n + 1) → ℝ} (hf : ContDiff ℝ 1 f)
    (φ : Sobolev.Test (fullBox (n + 1) R)) (i : Fin (n + 1)) :
    (∫ x in halfBox n R, fderiv ℝ f x (EuclideanSpace.single i 1) * φ x) =
      (if i = Fin.last n then
        -(∫ y in fullBox n R, f (physicalFace n y) * φ (physicalFace n y)) else 0) -
      ∫ x in halfBox n R, f x * fderiv ℝ φ x (EuclideanSpace.single i 1) := by
  have he := rectangle_coordinate_green (halfLower_lt hR) i hf φ.smooth φ.compact
  have ht : (∫ y in box (transverseLower i (halfLower n R)) (transverseUpper i (fun _ => R)),
      f (facePoint i (halfLower n R) R y) * φ (facePoint i (halfLower n R) R y)) = 0 := by
    apply integral_eq_zero_of_ae
    exact Eventually.of_forall fun y => by
      change f (facePoint i (halfLower n R) R y) * φ (facePoint i (halfLower n R) R y) = 0
      rw [fullBox_test_face_zero φ (facePoint i (halfLower n R) R y) i
        (Or.inl (facePoint_coordinate i (halfLower n R) R y)), mul_zero]
  rw [ht, zero_sub] at he
  by_cases hi : i = Fin.last n
  · subst i
    rw [if_pos rfl]
    have hlow : halfLower n R (Fin.last n) = 0 := by simp [halfLower]
    simp only [hlow, transverseLower_half_last, transverseUpper, facePoint_half_last] at he
    simpa only [fullBox, halfBox] using! he
  · have hl : (∫ y in box (transverseLower i (halfLower n R)) (transverseUpper i (fun _ => R)),
        f (facePoint i (halfLower n R) (halfLower n R i) y) *
          φ (facePoint i (halfLower n R) (halfLower n R i) y)) = 0 := by
      apply integral_eq_zero_of_ae
      exact Eventually.of_forall fun y => by
        change f (facePoint i (halfLower n R) (halfLower n R i) y) *
          φ (facePoint i (halfLower n R) (halfLower n R i) y) = 0
        have hy : facePoint i (halfLower n R) (halfLower n R i) y i = -R := by
          rw [facePoint_coordinate, halfLower, if_neg hi]
        rw [fullBox_test_face_zero φ _ i (Or.inr hy), mul_zero]
    rw [hl, neg_zero] at he
    simpa only [if_neg hi, halfBox] using he

theorem halfBox_divergence_green (hR : 0 < R)
    {V : Space (n + 1) → Space (n + 1)} (hV : ContDiff ℝ 1 V)
    (φ : Sobolev.Test (fullBox (n + 1) R)) :
    (∫ x in halfBox n R, coordinateDivergence V x * φ x) =
      -(∫ y in fullBox n R, V (physicalFace n y) (Fin.last n) * φ (physicalFace n y)) -
      ∫ x in halfBox n R, inner ℝ (V x) (gradient φ x) := by
  let e : Fin (n + 1) → Space (n + 1) := fun i => EuclideanSpace.single i 1
  have hv (i : Fin (n + 1)) := bounded_contDiff_hasH1Gradient
    (halfBox_open n R) (halfBox_bounded n R) (coordinate_component_contDiff hV i)
  have hφ := test_memLp (K := halfBox n R) φ.smooth φ.compact
  have hg (i : Fin (n + 1)) :
      MemLp (fun x => fderiv ℝ (fun y => V y i) x (e i)) 2 (volume.restrict (halfBox n R)) := by
    simpa only [inner_gradient_left] using (hv i).2.1.inner_const (𝕜 := ℝ) (e i)
  have hs : (∫ x in halfBox n R, coordinateDivergence V x * φ x) =
      ∑ i, ∫ x in halfBox n R, fderiv ℝ (fun y => V y i) x (e i) * φ x := by
    simp only [coordinateDivergence, Finset.sum_mul]
    exact integral_finsetSum Finset.univ (fun i _ => (hg i).integrable_mul hφ)
  have hi : (∫ x in halfBox n R, inner ℝ (V x) (gradient φ x)) =
      ∑ i, ∫ x in halfBox n R, V x i * fderiv ℝ φ x (e i) := by
    calc
      _ = ∫ x in halfBox n R, ∑ i, V x i * fderiv ℝ φ x (e i) := by
        apply integral_congr_ae
        exact Eventually.of_forall fun x => by
          simpa only [EuclideanSpace.inner_single_left, map_one, one_mul, e] using
            (coordinate_gradient_pairing (V x) φ x).symm
      _ = _ := integral_finsetSum Finset.univ fun i _ =>
        (hv i).1.integrable_mul (test_fderiv_memLp φ.smooth φ.compact (e i))
  rw [hs, hi]
  simp_rw [show ∀ i, (∫ x in halfBox n R, fderiv ℝ (fun y => V y i) x (e i) * φ x) =
      (if i = Fin.last n then
        -(∫ y in fullBox n R, V (physicalFace n y) i * φ (physicalFace n y)) else 0) -
      ∫ x in halfBox n R, V x i * fderiv ℝ φ x (e i) from
        fun i => halfBox_coordinate_green hR (coordinate_component_contDiff hV i) φ i]
  rw [Finset.sum_sub_distrib]
  simp

end HotSpots.Rectangles
