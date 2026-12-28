import HotSpots.Regularity.Elliptic.RegularLevelSmoothNeighborhood
import HotSpots.Regularity.DifferenceQuotients.LastCoordinates
import Mathlib.Analysis.InnerProductSpace.Projection.Reflection

/-! Orthogonal coordinates whose last direction is the inward unit normal.
The normal derivative of the defining function is strictly negative. -/
noncomputable section
set_option autoImplicit false
open Set
open scoped ContDiff

namespace HotSpots.NormalCoordinates
variable {n : ℕ}

def inwardFrame (g : Space (n + 1)) : Space (n + 1) ≃ₗᵢ[ℝ] Space (n + 1) :=
  (ℝ ∙ (EuclideanSpace.single (Fin.last n) 1 - (-unitNormal g)))ᗮ.reflection

theorem inwardFrame_last {g : Space (n + 1)} (hg : g ≠ 0) :
    inwardFrame g (EuclideanSpace.single (Fin.last n) 1) = -unitNormal g := by
  apply Submodule.reflection_sub
  have he := (EuclideanSpace.basisFun (Fin (n + 1)) ℝ).orthonormal.norm_eq_one (Fin.last n)
  simpa only [EuclideanSpace.basisFun_apply, norm_neg, unitNormal_norm hg] using he

theorem point_normal (t : ℝ) : LastCoordinates.point n (t, 0) = t • EuclideanSpace.single (Fin.last n) 1 := by
  apply PiLp.ext
  intro i
  refine Fin.lastCases ?_ (fun j => ?_) i
  · simp
  · simp [LastCoordinates.point_init, EuclideanSpace.single_apply]

def swapPoint (n : ℕ) : Space n × ℝ →L[ℝ] Space (n + 1) :=
  (LastCoordinates.point n).toContinuousLinearMap.comp
    ((ContinuousLinearMap.snd ℝ (Space n) ℝ).prod (ContinuousLinearMap.fst ℝ (Space n) ℝ))

def inwardJoint (q : Space (n + 1) → ℝ) (x : Space (n + 1)) (p : Space n × ℝ) : ℝ :=
  q (inwardFrame (gradient q x) (swapPoint n p) + x)

theorem inwardJoint_smooth {q : Space (n + 1) → ℝ} (hq : ContDiff ℝ ∞ q) (x : Space (n + 1)) :
    ContDiff ℝ ∞ (inwardJoint q x) :=
  hq.comp (((inwardFrame (gradient q x)).toContinuousLinearEquiv.contDiff.comp (swapPoint n).contDiff).add contDiff_const)

theorem inwardJoint_normal {q : Space (n + 1) → ℝ} (hq : ContDiff ℝ ∞ q) (x : Space (n + 1))
    (hg : gradient q x ≠ 0) :
    (fderiv ℝ (inwardJoint q x) 0).comp (ContinuousLinearMap.inr ℝ (Space n) ℝ) =
      (scalarEquiv (-‖gradient q x‖) (neg_ne_zero.mpr (norm_ne_zero_iff.mpr hg))).toContinuousLinearMap := by
  let L := (inwardFrame (gradient q x)).toContinuousLinearEquiv
  have ha : HasFDerivAt (fun p : Space n × ℝ => L (swapPoint n p) + x)
      (L.toContinuousLinearMap.comp (swapPoint n)) 0 :=
    (L.hasFDerivAt.comp 0 (swapPoint n).hasFDerivAt).add_const x
  have hf : HasFDerivAt q (fderiv ℝ q x) (L (swapPoint n 0) + x) := by
    simpa only [map_zero, zero_add] using ((hq.differentiable (by simp)) x).hasFDerivAt
  have hj := hf.comp 0 ha
  change HasFDerivAt (inwardJoint q x) ((fderiv ℝ q x).comp (L.toContinuousLinearMap.comp (swapPoint n))) 0 at hj
  rw [hj.fderiv]
  apply ContinuousLinearMap.ext
  intro t
  change (fderiv ℝ q x) (inwardFrame (gradient q x) (LastCoordinates.point n (t, 0))) = -‖gradient q x‖ * t
  rw [point_normal, map_smul, inwardFrame_last hg, map_smul, map_neg, ← inner_gradient_left, inner_unitNormal hg]
  change t * (-‖gradient q x‖) = -‖gradient q x‖ * t
  ring

end HotSpots.NormalCoordinates
