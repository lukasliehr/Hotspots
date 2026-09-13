import HotSpots.Foundations.WeightedDomainEquality
import HotSpots.Foundations.IntervalWeightedEndpoint
import HotSpots.Foundations.CylinderMixedSpace

/-! The zero-dimensional transverse cylinder is exactly the original interval,
including its actual zero-left-trace form domain. -/
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 800000
set_option backward.isDefEq.respectTransparency false
open MeasureTheory Set Filter
namespace HotSpots.Interval
open WeightedSobolev

theorem domain_eq_zeroCylinder (A : ℝ) : domain A = Cylinder.domain A (univ : Set (Space 0)) := by
  ext x
  simp only [domain, Cylinder.domain, mem_preimage, mem_prod, mem_univ, and_true,
    Cylinder.coordinate_head, RealLine.coordinate_apply]

theorem zero_transverse_bounded : Bornology.IsBounded (univ : Set (Space 0)) := by
  have he : (univ : Set (Space 0)) = {0} := by ext x; simp [Subsingleton.elim x 0]
  rw [he]
  exact Bornology.isBounded_singleton

theorem zeroCylinder_point (x : ℝ) (y : Space 0) : Cylinder.point 0 (x, y) = RealLine.point x := by
  apply PiLp.ext
  intro i
  have hi : i = 0 := Fin.ext (by omega)
  subst i
  simp only [Cylinder.point_head, RealLine.point_apply]

theorem zeroCylinder_axial (x : Space 1) : Cylinder.axial 0 x = RealLine.coordinate x := rfl

variable {A : ℝ} (hA : 0 < A) (W : Weight (domain A))

abbrev cylinderWeight : Weight (Cylinder.domain A (univ : Set (Space 0))) :=
  W.castDomain (domain_eq_zeroCylinder A)

theorem cylinderTrace_ae (u : graph W) :
    Cylinder.weightedTrace hA isOpen_univ zero_transverse_bounded convex_univ univ_nonempty
      (cylinderWeight W) false (castGraph (domain_eq_zeroCylinder A) W u) =ᵐ[volume.restrict univ]
        (fun _ => weightedLeftTrace hA W u) := by
  have ht := Cylinder.weightedTrace_ae hA isOpen_univ zero_transverse_bounded convex_univ
    univ_nonempty (cylinderWeight W) false (castGraph (domain_eq_zeroCylinder A) W u)
  apply ht.trans
  apply Eventually.of_forall
  intro y
  rw [weightedLeftTrace_formula hA W u]
  simp only [Cylinder.traceValue, Bool.false_eq_true, ↓reduceIte, zeroCylinder_point,
    castGraph_scalar, castScalar_apply, castGraph_gradient_apply, zeroCylinder_axial,
    Function.comp_def]

theorem castGraph_mem_cylinderMixed (u : graph W) :
    castGraph (domain_eq_zeroCylinder A) W u ∈
      Cylinder.mixedSpace hA isOpen_univ zero_transverse_bounded convex_univ univ_nonempty (cylinderWeight W) ↔
    u ∈ mixedSpace hA W := by
  rw [Cylinder.mem_mixedSpace, mem_mixedSpace]
  constructor
  · intro hz
    have he := cylinderTrace_ae hA W u
    rw [hz] at he
    have hc : ∀ᵐ y : Space 0 ∂volume.restrict univ, (0 : ℝ) = weightedLeftTrace hA W u :=
      (Lp.coeFn_zero ℝ 2 (volume.restrict univ)).symm.trans he
    exact (Filter.Eventually.exists hc).choose_spec.symm
  · intro hz
    apply Lp.ext
    exact ((cylinderTrace_ae hA W u).trans (Eventually.of_forall fun _ => hz)).trans
      (Lp.coeFn_zero ℝ 2 (volume.restrict univ)).symm

end HotSpots.Interval
