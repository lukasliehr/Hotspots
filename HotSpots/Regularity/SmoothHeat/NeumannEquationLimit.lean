import HotSpots.Regularity.Elliptic.NeumannEquationSpace

/-! The original all-tests equation is preserved by strong H1 convergence
of the solution and strong finite-array convergence of the source. -/
noncomputable section
set_option autoImplicit false
open MeasureTheory Set Filter
open scoped Topology

namespace HotSpots
variable {d m : ℕ} {D : Set (Space d)} {w : Space d → ℝ}

theorem NeumannEquation.of_tendsto (hw : AEStronglyMeasurable w (volume.restrict D))
    {B : ℝ} (hb : ∀ᵐ x ∂volume.restrict D, ‖w x‖ ≤ B)
    {u : ℕ → Sobolev.graph D} {v : Sobolev.graph D}
    {F : ℕ → WeakArray.graph D m} {G : WeakArray.graph D m}
    (hu : Tendsto u atTop (𝓝 v)) (hF : Tendsto F atTop (𝓝 G))
    (he : ∀ N, NeumannEquation D w (Sobolev.gradientMap D (u N)) (WeakArray.scalarMap D m (F N))) :
    NeumannEquation D w (Sobolev.gradientMap D v) (WeakArray.scalarMap D m G) := by
  apply (NeumannData.mem_space_iff w hw hb (v, G)).mp
  apply (NeumannData.space_isClosed w hw hb m).mem_of_tendsto (hu.prodMk_nhds hF)
  exact Eventually.of_forall (fun N => (NeumannData.mem_space_iff w hw hb (u N, F N)).mpr (he N))

end HotSpots
