import HotSpots.Regularity.Elliptic.InteriorFluxGradient
import HotSpots.Regularity.Elliptic.CoordinateVectorField
import HotSpots.Regularity.Elliptic.WeakGradientSymmetry

/-! The corresponding interior argument uses compact H1 tests and all
coordinate directions on the full box. -/
noncomputable section
set_option autoImplicit false
open MeasureTheory Set Filter

namespace HotSpots.InteriorPDE
open Rectangles BoundaryEnergy
variable {n : ℕ} {R : ℝ} {A : Coefficients n R}

theorem Coefficients.entry_partial (A : Coefficients n R) (i j : Fin (n + 1))
    {x : Space (n + 1)} (hx : x ∈ interiorBox n R) (v : Space (n + 1)) :
    fderiv ℝ (A.entry i j) x v =
      inner ℝ (EuclideanSpace.single i 1) (fderiv ℝ A.matrix x v (EuclideanSpace.single j 1)) := by
  rw [A.entry_fderiv i j hx]
  rfl

def Solution.tangentCorrection (z : Solution A) (a : Fin (n + 1)) (x : Space (n + 1)) : Space (n + 1) :=
  fderiv ℝ A.matrix x (EuclideanSpace.single a 1) (z.Du x)

def Solution.tangentSource (z : Solution A) (a : Fin (n + 1)) : Space (n + 1) → Space (n + 1) :=
  vectorPartial z.DG (EuclideanSpace.single a 1) - z.tangentCorrection a

theorem Solution.tangentCorrection_memLp (z : Solution A) (a : Fin (n + 1)) :
    MemLp (z.tangentCorrection a) 2 (volume.restrict (interiorBox n R)) := by
  have hc : ContinuousOn (fun x => fderiv ℝ A.matrix x (EuclideanSpace.single a 1)) (interiorBox n R) :=
    (ContinuousLinearMap.apply ℝ (Space (n + 1) →L[ℝ] Space (n + 1)) (EuclideanSpace.single a 1)).continuous.comp_continuousOn
      (A.regular.continuousOn_fderiv_of_isOpen (interiorBox_open n R) le_rfl)
  apply L2Raw.operator_memLp (hc.aestronglyMeasurable (interiorBox_open n R).measurableSet) z.weak.2.1
  filter_upwards [ae_restrict_mem (interiorBox_open n R).measurableSet] with x hx
  have he := (fderiv ℝ A.matrix x).le_opNorm (EuclideanSpace.single a 1)
  rw [coordinate_norm_one, mul_one] at he
  exact he.trans (A.deriv_bounded x hx)

theorem Solution.tangentSource_memLp (z : Solution A) (a : Fin (n + 1)) :
    MemLp (z.tangentSource a) 2 (volume.restrict (interiorBox n R)) :=
  (vectorPartial_memLp (fun i => (z.vector_weak i).2.1) (EuclideanSpace.single a 1)).sub
    (z.tangentCorrection_memLp a)

theorem Solution.fluxGradient_direction (z : Solution A)
    (H : Fin (n + 1) → Space (n + 1) → Space (n + 1))
    (i : Fin (n + 1)) {x : Space (n + 1)} (hx : x ∈ interiorBox n R) (v : Space (n + 1)) :
    inner ℝ (z.fluxGradient H i x) v =
      inner ℝ (EuclideanSpace.single i 1) (A.matrix x (vectorPartial H v x)) +
      inner ℝ (EuclideanSpace.single i 1) (fderiv ℝ A.matrix x v (z.Du x)) - inner ℝ (z.DG i x) v := by
  have h₁ := L2Coordinates.coordinate_apply (EuclideanSpace.basisFun (Fin (n + 1)) ℝ)
    (A.matrix x) i (vectorPartial H v x)
  have h₂ := L2Coordinates.coordinate_apply (EuclideanSpace.basisFun (Fin (n + 1)) ℝ)
    (fderiv ℝ A.matrix x v) i (z.Du x)
  simp only [EuclideanSpace.basisFun_apply, vectorPartial_coordinate] at h₁ h₂
  rw [h₁, h₂]
  simp only [Solution.fluxGradient, Pi.sub_apply, Finset.sum_apply, inner_sub_left,
    sum_inner, inner_add_left, real_inner_smul_left, inner_gradient_left, Finset.sum_add_distrib]
  congr 2
  apply Finset.sum_congr rfl
  intro j _
  rw [A.entry_partial i j hx]
  change z.component j x * _ = _ * z.component j x
  ring

theorem Solution.vectorPartial_gradient (z : Solution A)
    {H : Fin (n + 1) → Space (n + 1) → Space (n + 1)}
    (hH : ∀ j, HasH1Gradient (interiorBox n R) (z.component j) (H j)) (a : Fin (n + 1)) :
    vectorPartial H (EuclideanSpace.single a 1) =ᵐ[volume.restrict (interiorBox n R)] H a := by
  have hs := fun i => z.weak.gradient_symmetry (interiorBox_open n R) hH i a
  filter_upwards [Filter.eventually_all.mpr hs] with x hx
  let e := EuclideanSpace.basisFun (Fin (n + 1)) ℝ
  calc
    _ = ∑ i, inner ℝ (e i) (vectorPartial H (EuclideanSpace.single a 1) x) • e i := (e.sum_repr' _).symm
    _ = ∑ i, inner ℝ (e i) (H a x) • e i := by
      apply Finset.sum_congr rfl
      intro i _
      congr 1
      simp only [e, EuclideanSpace.basisFun_apply, vectorPartial_coordinate]
      exact (hx i).symm.trans (real_inner_comm _ _)
    _ = H a x := e.sum_repr' _

end HotSpots.InteriorPDE
