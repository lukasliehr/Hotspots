import HotSpots.Regularity.DifferenceQuotients.WeakPartialGraph
import HotSpots.Spectrum.Forms.NeumannResolvent
import HotSpots.Heat.Gradient.DirectionalCalculus

/-! Compact smooth tests remain admissible under directional differentiation. -/
noncomputable section
set_option autoImplicit false
open MeasureTheory Set Filter
open scoped Topology ContDiff

namespace HotSpots.Sobolev.Test
variable {d : ℕ} {D : Set (Space d)}

def direction (φ : Sobolev.Test D) (v : Space d) : Sobolev.Test D where
  toFun := ClassicalPDE.directional v φ
  smooth := contDiff_iff_contDiffAt.mpr fun x =>
    ClassicalPDE.directional_contDiffAt φ.smooth.contDiffAt (m := ∞) (by simp) v
  compact := φ.compact.fderiv_apply ℝ v
  supported := by
    apply (closure_minimal ?_ isClosed_closure).trans φ.supported
    intro x hx
    by_contra hn
    apply hx
    change fderiv ℝ φ x v = 0
    rw [fderiv_of_notMem_tsupport ℝ hn]
    rfl

theorem direction_apply (φ : Sobolev.Test D) (v x : Space d) :
    direction φ v x = fderiv ℝ φ x v := rfl

theorem direction_commute (φ : Sobolev.Test D) (v w x : Space d) :
    direction (direction φ v) w x = direction (direction φ w) v x :=
  ClassicalPDE.directional_commute (φ.smooth.contDiffAt.of_le (by decide)) w v

end HotSpots.Sobolev.Test

namespace HotSpots.WeakPartial
variable {d : ℕ} {D : Set (Space d)}

theorem test_pairings_injective (ho : IsOpen D) (f g : Scalar D)
    (h : ∀ φ : Sobolev.Test D, inner ℝ f (testValue φ) = inner ℝ g (testValue φ)) : f = g := by
  apply sub_eq_zero.mp
  apply Sobolev.eq_zero_of_test_integrals ho (f - g)
  intro φ
  have hi : inner ℝ (f - g) (testValue φ) = 0 := by rw [inner_sub_left, h φ, sub_self]
  rw [inner_testValue] at hi
  simpa only [mul_comm] using hi

theorem ae_eq_of_test_integrals (ho : IsOpen D) {f g : Space d → ℝ}
    (hf : MemLp f 2 (volume.restrict D)) (hg : MemLp g 2 (volume.restrict D))
    (h : ∀ φ : Sobolev.Test D, (∫ x in D, f x * φ x) = ∫ x in D, g x * φ x) :
    f =ᵐ[volume.restrict D] g := by
  have he : hf.toLp f = hg.toLp g := by
    apply test_pairings_injective ho
    intro φ
    rw [inner_testValue, inner_testValue]
    calc
      _ = ∫ x in D, f x * φ x := integral_congr_ae (hf.coeFn_toLp.mul EventuallyEq.rfl)
      _ = ∫ x in D, g x * φ x := h φ
      _ = _ := integral_congr_ae (hg.coeFn_toLp.symm.mul EventuallyEq.rfl)
  exact hf.coeFn_toLp.symm.trans (he ▸ hg.coeFn_toLp)

end HotSpots.WeakPartial
