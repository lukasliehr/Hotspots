import HotSpots.Regularity.BoundaryH2.BoundaryDerivativeData
import HotSpots.Regularity.BoundaryH2.BoundaryFluxEquation

/-! Each coefficient-gradient product has the actual known directional
weak derivative and an explicit uniform L2 bound. -/
noncomputable section
set_option autoImplicit false
open MeasureTheory Set Filter

namespace HotSpots.BoundaryPDE
open Rectangles L2Raw BoundaryEnergy
variable {n : ℕ} {r R K : ℝ} {A : Coefficients n R} {z : Solution A}

def Solution.term (z : Solution A) (i j : Fin (n + 1)) (x : Space (n + 1)) : ℝ :=
  A.entry i j x * z.component j x

def MixedData.termDerivative (H : MixedData z r K) (i j k : Fin (n + 1)) (x : Space (n + 1)) : ℝ :=
  A.entry i j x * H.entry k j x + fderiv ℝ (A.entry i j) x (EuclideanSpace.single k 1) * z.component j x

theorem MixedData.term_weak (H : MixedData z r K) (hr : 0 < r) (hrR : r ≤ R)
    (i j k : Fin (n + 1)) (hkj : k ≠ Fin.last n ∨ j ≠ Fin.last n) :
    HasWeakPartial (halfBox n r) (EuclideanSpace.single k 1) (z.term i j) (H.termDerivative i j k) := by
  have hsub : halfBox n r ⊆ halfBox n R := box_subset (halfLower_antitone hrR) (fun _ => hrR)
  apply (H.weak k j hkj).c1_mul (halfBox_open n r) (halfBox_bounded n r) (halfBox_convex n r) (halfBox_nonempty hr)
    ((A.entry_regular i j).mono hsub)
  · filter_upwards [ae_restrict_mem (halfBox_open n r).measurableSet] with x hx
    exact A.entry_bound i j (hsub hx)
  · filter_upwards [ae_restrict_mem (halfBox_open n r).measurableSet] with x hx
    exact A.entry_gradient_bound i j (hsub hx)

theorem MixedData.termDerivative_size_le (H : MixedData z r K) (hrR : r ≤ R) (i j k : Fin (n + 1)) :
    size (volume.restrict (halfBox n r)) (H.termDerivative i j k) ≤
      (A.bound * K + A.derivBound) * z.sourceSize := by
  have hsub : halfBox n r ⊆ halfBox n R := box_subset (halfLower_antitone hrR) (fun _ => hrR)
  have hb : ∀ᵐ x ∂volume.restrict (halfBox n r), ‖A.entry i j x‖ ≤ A.bound := by
    filter_upwards [ae_restrict_mem (halfBox_open n r).measurableSet] with x hx
    exact A.entry_bound i j (hsub hx)
  have hd : ∀ᵐ x ∂volume.restrict (halfBox n r), ‖gradient (A.entry i j) x‖ ≤ A.derivBound := by
    filter_upwards [ae_restrict_mem (halfBox_open n r).measurableSet] with x hx
    exact A.entry_gradient_bound i j (hsub hx)
  have he := HasWeakPartial.c1_derivative_size_le (halfBox_open n r) ((A.entry_regular i j).mono hsub)
    A.bound_nonneg A.derivBound_nonneg hb hd (z.first_partial hrR j).2.1 (Lp.memLp (H.entry k j))
    (EuclideanSpace.single k 1)
  simp only [coordinate_norm_one, mul_one, size_lp] at he
  change size (volume.restrict (halfBox n r)) (H.termDerivative i j k) ≤
    A.bound * ‖H.entry k j‖ + A.derivBound * size (volume.restrict (halfBox n r)) (z.component j) at he
  have h₁ := mul_le_mul_of_nonneg_left (H.norm_bound k j) A.bound_nonneg
  have h₂ := mul_le_mul_of_nonneg_left (z.component_size_le hrR j) A.derivBound_nonneg
  nlinarith only [he, h₁, h₂]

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

end HotSpots.BoundaryPDE
