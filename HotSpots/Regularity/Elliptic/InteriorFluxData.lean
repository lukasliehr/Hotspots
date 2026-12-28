import HotSpots.Regularity.BoundaryH2.InteriorHessian
import HotSpots.Regularity.Elliptic.InteriorCoefficientEntries

/-! Actual interior matrix flux and its finite coordinate expansion. -/
noncomputable section
set_option autoImplicit false
open MeasureTheory Set Filter

namespace HotSpots.InteriorPDE
open Rectangles L2Raw
variable {n : ℕ} {R : ℝ} {A : Coefficients n R}

def Solution.flux (z : Solution A) (x : Space (n + 1)) : Space (n + 1) := A.matrix x (z.Du x) - z.G x

def Solution.fluxComponent (z : Solution A) (i : Fin (n + 1)) (x : Space (n + 1)) : ℝ :=
  inner ℝ (EuclideanSpace.single i 1) (z.flux x)

theorem Solution.principalFlux_memLp (z : Solution A) :
    MemLp (fun x => A.matrix x (z.Du x)) 2 (volume.restrict (interiorBox n R)) := by
  apply operator_memLp (A.regular.continuousOn.aestronglyMeasurable (interiorBox_open n R).measurableSet) z.weak.2.1
  filter_upwards [ae_restrict_mem (interiorBox_open n R).measurableSet] with x hx
  exact A.bounded x hx

theorem Solution.flux_memLp (z : Solution A) : MemLp z.flux 2 (volume.restrict (interiorBox n R)) :=
  z.principalFlux_memLp.sub z.vector

theorem Solution.fluxComponent_memLp (z : Solution A) (i : Fin (n + 1)) :
    MemLp (z.fluxComponent i) 2 (volume.restrict (interiorBox n R)) :=
  (innerSL ℝ (EuclideanSpace.single i 1)).comp_memLp' z.flux_memLp

def Solution.sourceComponent (z : Solution A) (j : Fin (n + 1)) (x : Space (n + 1)) : ℝ :=
  inner ℝ (EuclideanSpace.single j 1) (z.G x)

def Solution.sourcePartial (z : Solution A) (j k : Fin (n + 1)) (x : Space (n + 1)) : ℝ :=
  inner ℝ (z.DG j x) (EuclideanSpace.single k 1)

theorem Solution.sourceComponent_weak (z : Solution A) {r : ℝ} (hrR : r ≤ R) (j k : Fin (n + 1)) :
    HasWeakPartial (interiorBox n r) (EuclideanSpace.single k 1) (z.sourceComponent j) (z.sourcePartial j k) :=
  ((z.vector_weak j).restrict (box_subset (interiorLower_antitone hrR) (fun _ => hrR))).weakPartial _

def Solution.term (z : Solution A) (i j : Fin (n + 1)) (x : Space (n + 1)) : ℝ :=
  A.entry i j x * z.component j x

theorem Solution.fluxComponent_expand (z : Solution A) (i : Fin (n + 1)) (x : Space (n + 1)) :
    z.fluxComponent i x = (∑ j, z.term i j x) - z.sourceComponent i x := by
  change inner ℝ (EuclideanSpace.single i 1) (A.matrix x (z.Du x) - z.G x) = _
  rw [inner_sub_right]
  congr 1
  let e := EuclideanSpace.basisFun (Fin (n + 1)) ℝ
  have he := congrArg (A.matrix x) (e.sum_repr' (z.Du x))
  simp only [map_sum, map_smul] at he
  rw [← he, inner_sum]
  apply Finset.sum_congr rfl
  intro j _
  simp only [real_inner_smul_right, e, EuclideanSpace.basisFun_apply, Solution.term,
    Coefficients.entry, Solution.component]
  ring

end HotSpots.InteriorPDE
