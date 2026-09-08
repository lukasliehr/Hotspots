import HotSpots.Foundations.InteriorFiniteRegularity
import HotSpots.Foundations.EllipticEquationSpace
import HotSpots.Foundations.WeakArrayClosedGraphLift
import HotSpots.Foundations.L2RestrictionOperators

/-! Quantitative local finite regularity on the complete space of actual
full-test interior equation/data tuples. -/
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 800000
set_option synthInstance.maxHeartbeats 100000
open MeasureTheory Set Filter
open scoped ContDiff

namespace HotSpots.InteriorPDE
open Rectangles WeakArray
variable {n : ℕ} {r R : ℝ}

def Coefficients.dataSpace (A : Coefficients n R) (m : ℕ) :
    Submodule ℝ (EllipticData.Ambient (interiorBox n R) m) :=
  EllipticData.space A.matrix
    (A.regular.continuousOn.aestronglyMeasurable (interiorBox_open n R).measurableSet)
    A.bound_nonneg ((ae_restrict_mem (interiorBox_open n R).measurableSet).mono A.bounded)
    (Admissible R) m

instance Coefficients.dataSpace_complete (A : Coefficients n R) (m : ℕ) :
    CompleteSpace (A.dataSpace m) := by unfold Coefficients.dataSpace; infer_instance

def Coefficients.dataSolution (A : Coefficients n R) (m : ℕ) (x : A.dataSpace m) : Solution A where
  u := EllipticData.scalar (interiorBox n R) m x.val
  Du := EllipticData.gradient (interiorBox n R) m x.val
  f := EllipticData.source (interiorBox n R) m x.val
  G := EllipticData.vector (interiorBox n R) m x.val
  DG i y := (Classical.choose ((EllipticData.vector_order x.val i).mono (show 1 ≤ m + 1 by omega)).exists_gradient) y
  weak := Sobolev.hasH1Gradient (EllipticData.uMap (interiorBox n R) m x.val)
  source := Lp.memLp _
  vector := Lp.memLp _
  vector_weak i := Classical.choose_spec
    ((EllipticData.vector_order x.val i).mono (show 1 ≤ m + 1 by omega)).exists_gradient
  equation := (EllipticData.mem_space_iff _ _ _ _ _ x.val).mp x.property

def Coefficients.restrictedScalar (A : Coefficients n R) (m : ℕ) (hrR : r ≤ R) :
    A.dataSpace m →L[ℝ] WeakPartial.Scalar (interiorBox n r) :=
  (L2Restriction.restrictL (interiorBox_open n r).measurableSet
    (Measure.restrict_restrict_of_subset (box_subset (interiorLower_antitone hrR) (fun _ => hrR))).symm).comp
    ((EllipticData.scalar (interiorBox n R) m).comp (A.dataSpace m).subtypeL)

theorem Coefficients.restrictedScalar_ae (A : Coefficients n R) (m : ℕ) (hrR : r ≤ R)
    (x : A.dataSpace m) : A.restrictedScalar m hrR x =ᵐ[volume.restrict (interiorBox n r)]
      (A.dataSolution m x).u :=
  L2Restriction.restrict_ae
    (Measure.restrict_restrict_of_subset (box_subset (interiorLower_antitone hrR) (fun _ => hrR))).symm (EllipticData.scalar (interiorBox n R) m x.val)

theorem Coefficients.finite_estimate (m : ℕ) (A : Coefficients n R)
    (hA : ContDiff ℝ ∞ A.matrix) (hr : 0 < r) (hrR : r < R) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ x : A.dataSpace m, ∃ U : WeakArray.graph (interiorBox n r) (m + 2),
      WeakArray.scalarMap (interiorBox n r) (m + 2) U =ᵐ[volume.restrict (interiorBox n r)] (A.dataSolution m x).u ∧
      ‖U‖ ≤ C * (‖x.val.1‖ + ‖x.val.2.1‖ + ‖x.val.2.2‖) := by
  have hreg (x : A.dataSpace m) : RawOrder (interiorBox n r) (m + 2) (A.restrictedScalar m hrR.le x) := by
    have hf : RawOrder (interiorBox n R) m (A.dataSolution m x).f := EllipticData.source_order x.val
    have hG (i : Fin (n + 1)) : RawOrder (interiorBox n R) (m + 1) ((A.dataSolution m x).sourceComponent i) :=
      EllipticData.vector_order x.val i
    exact (A.finite_order m hA hr hrR (A.dataSolution m x) hf hG).congr
      (A.restrictedScalar_ae m hrR.le x).symm
  obtain ⟨C, hC, h⟩ := @exists_bounded_lift ↥(A.dataSpace m) inferInstance inferInstance inferInstance (n + 1) (m + 2) _ (interiorBox_open n r) (A.restrictedScalar m hrR.le) hreg
  refine ⟨C, hC, ?_⟩
  intro x
  obtain ⟨U, hu, hb⟩ := h x
  refine ⟨U, ?_, hb.trans (mul_le_mul_of_nonneg_left ?_ hC)⟩
  · rw [hu]
    exact A.restrictedScalar_ae m hrR.le x
  · change max ‖x.val.1‖ (max ‖x.val.2.1‖ ‖x.val.2.2‖) ≤ _
    have ha := norm_nonneg x.val.1
    have hf := norm_nonneg x.val.2.1
    have hg := norm_nonneg x.val.2.2
    exact max_le (by linarith) (max_le (by linarith) (by linarith))

end HotSpots.InteriorPDE
