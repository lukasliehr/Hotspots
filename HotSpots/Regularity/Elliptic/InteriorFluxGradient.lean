import HotSpots.Regularity.Elliptic.InteriorFluxData
import HotSpots.Regularity.Elliptic.WeakGradientFiniteSum

/-! The corresponding interior argument uses compact H1 tests and all
coordinate directions on the full box. -/
noncomputable section
set_option autoImplicit false
open MeasureTheory Set Filter

namespace HotSpots.InteriorPDE
open Rectangles
variable {n : ℕ} {R : ℝ} {A : Coefficients n R}

def Solution.fluxGradient (z : Solution A) (H : Fin (n + 1) → Space (n + 1) → Space (n + 1))
    (i : Fin (n + 1)) : Space (n + 1) → Space (n + 1) :=
  (∑ j, fun x => A.entry i j x • H j x + z.component j x • gradient (A.entry i j) x) - z.DG i

theorem Solution.fluxGradient_weak (z : Solution A) (hR : 0 < R)
    {H : Fin (n + 1) → Space (n + 1) → Space (n + 1)}
    (hH : ∀ j, HasH1Gradient (interiorBox n R) (z.component j) (H j)) (i : Fin (n + 1)) :
    HasH1Gradient (interiorBox n R) (z.fluxComponent i) (z.fluxGradient H i) := by
  have hp (j : Fin (n + 1)) : HasH1Gradient (interiorBox n R) (z.term i j)
      (fun x => A.entry i j x • H j x + z.component j x • gradient (A.entry i j) x) := by
    apply (hH j).c1_mul (interiorBox_open n R) (interiorBox_bounded n R) (interiorBox_convex n R) (interiorBox_nonempty hR)
      (A.entry_regular i j)
    · filter_upwards [ae_restrict_mem (interiorBox_open n R).measurableSet] with x hx
      exact A.entry_bound i j hx
    · filter_upwards [ae_restrict_mem (interiorBox_open n R).measurableSet] with x hx
      exact A.entry_gradient_bound i j hx
  have hs := HasH1Gradient.sum Finset.univ (fun j => z.term i j)
    (fun j x => A.entry i j x • H j x + z.component j x • gradient (A.entry i j) x) (fun j _ => hp j)
  apply (hs.sub (z.vector_weak i)).congr ?_ EventuallyEq.rfl
  exact Eventually.of_forall fun x => by
    simp only [Pi.sub_apply, Finset.sum_apply]
    exact (z.fluxComponent_expand i x).symm

end HotSpots.InteriorPDE
