import HotSpots.Heat.Comparison.BallHeatOrthogonal
import HotSpots.Heat.Comparison.BallRadialMean
import Mathlib.Analysis.InnerProductSpace.Projection.Reflection

/-! Radial symmetry of the constructed ordinary heat on a ball. -/

noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 800000
open Set Metric
open scoped Topology NNReal

namespace HotSpots.OrdinaryBallHeat
variable {n : ℕ} {R : ℝ}

theorem exists_orthogonal_of_norm_eq (x y : Space n) (h : ‖x‖ = ‖y‖) :
    ∃ S : Space n ≃ₗᵢ[ℝ] Space n, S x = y := by
  by_cases hz : x + y = 0
  · refine ⟨LinearIsometryEquiv.neg ℝ, ?_⟩
    change -x = y
    exact (neg_eq_iff_add_eq_zero).mpr hz
  · refine ⟨(ℝ ∙ (x + y)).reflection, ?_⟩
    have hn : ‖x + y‖ ^ 2 ≠ 0 := pow_ne_zero _ (norm_ne_zero_iff.mpr hz)
    have hi : ‖x + y‖ ^ 2 = 2 * inner ℝ (x + y) x := by
      rw [norm_add_sq_real, inner_add_left, real_inner_self_eq_norm_sq,
        real_inner_comm y x, h]
      ring
    have hc : (2 : ℝ) * (inner ℝ (x + y) x / ‖x + y‖ ^ 2) = 1 := by
      field_simp
      exact hi.symm
    rw [Submodule.reflection_singleton_apply]
    rw [two_smul]
    rw [← add_smul]
    change (inner ℝ (x + y) x / ‖x + y‖ ^ 2 + inner ℝ (x + y) x / ‖x + y‖ ^ 2) • (x + y) - x = y
    rw [← two_mul, hc, one_smul]
    abel

def Radial (f : C(closure (ball (0 : Space n) R), ℝ)) : Prop :=
  ∀ x y : closure (ball (0 : Space n) R), ‖(x : Space n)‖ = ‖(y : Space n)‖ → f x = f y

theorem pullback_of_radial {f : C(closure (ball (0 : Space n) R), ℝ)}
    (hf : Radial f) (S : Space n ≃ₗᵢ[ℝ] Space n) : pullback S f = f := by
  ext x
  exact hf (closedAction S x) x (S.norm_map x)

theorem radial_of_pullback_invariant {f : C(closure (ball (0 : Space n) R), ℝ)}
    (hf : ∀ S : Space n ≃ₗᵢ[ℝ] Space n, pullback S f = f) : Radial f := by
  intro x y hxy
  obtain ⟨S, hS⟩ := exists_orthogonal_of_norm_eq (n := n) x.val y.val hxy
  have hval := congrArg (fun g : C(closure (ball (0 : Space n) R), ℝ) => g x) (hf S)
  change f (closedAction S x) = f x at hval
  have hxy' : closedAction S x = y := Subtype.ext hS
  rw [hxy'] at hval
  exact hval.symm

theorem normSquare_radial : Radial (normSquare (n := n) (R := R)) := by
  intro x y hxy
  change ‖(x : Space n)‖ ^ 2 = ‖(y : Space n)‖ ^ 2
  rw [hxy]

variable [CompactSpace (closure (ball (0 : Space n) R))]
  [MeasureTheory.IsFiniteMeasure (MeasureTheory.volume.restrict (ball (0 : Space n) R))]

theorem heat_radial (hn : 0 < n) (hR : 0 < R) (t : ℝ≥0)
    {f : C(closure (ball (0 : Space n) R), ℝ)} (hf : Radial f) :
    Radial (heat hn hR t f) :=
  radial_of_pullback_invariant (fun S => heat_invariant hn hR S t f (pullback_of_radial hf S))

theorem heat_normSquare_radial (hn : 0 < n) (hR : 0 < R) (t : ℝ≥0) :
    Radial (heat hn hR t normSquare) := heat_radial hn hR t normSquare_radial

end HotSpots.OrdinaryBallHeat
