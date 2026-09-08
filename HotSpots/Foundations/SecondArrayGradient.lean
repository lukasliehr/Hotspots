import HotSpots.Foundations.FirstWeakArray
import HotSpots.Foundations.FiniteWeakArrayOrders

/-! An actual order-two array gives H1 regularity of every coordinate of
the original weak gradient, by uniqueness of the first weak derivatives. -/
noncomputable section
set_option autoImplicit false
open MeasureTheory Set Filter

namespace HotSpots.WeakArray
variable {d : ℕ} {D : Set (Space d)} {f : Space d → ℝ} {G : Space d → Space d}

theorem gradient_coordinates_h1 (ho : IsOpen D) (hf : HasH1Gradient D f G)
    (u : graph D 2) (hu : scalarMap D 2 u =ᵐ[volume.restrict D] f) :
    ∃ H : Fin d → Sobolev.VectorL2 D, ∀ a,
      HasH1Gradient D (fun x => inner ℝ (EuclideanSpace.single a 1) (G x)) (H a) := by
  let V := fun a => derivativeArray (m := 1) ho a u
  refine ⟨fun a => oneGradient (V a).val, ?_⟩
  intro a
  have hp := (derivativeArray_scalar_weak (m := 1) ho a u).congr hu EventuallyEq.rfl
  have he := hp.unique (hf.weakPartial (EuclideanSpace.single a 1)) ho
  have hg := (one_mem_graph_iff (V a).val).mp (V a).property
  apply hg.congr ?_ EventuallyEq.rfl
  filter_upwards [he] with x hx
  exact hx.trans (real_inner_comm _ _)

end HotSpots.WeakArray
