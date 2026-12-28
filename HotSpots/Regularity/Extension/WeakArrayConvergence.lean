import HotSpots.Regularity.DifferenceQuotients.FiniteWeakArrays

/-! Strong convergence in a finite weak array is exactly convergence of all
its scalar derivative classes. -/
noncomputable section
set_option autoImplicit false
open MeasureTheory Set Filter
open scoped Topology

namespace HotSpots.WeakArray
variable {d m : ℕ} {D : Set (Space d)} {ι : Type*} {l : Filter ι}

theorem tendsto_of_components {u : ι → graph D m} {z : graph D m}
    (h : ∀ w : Word d m, Tendsto (fun i => (u i).val w) l (𝓝 (z.val w))) :
    Tendsto u l (𝓝 z) := by
  apply (tendsto_subtype_rng).mpr
  have hp : Tendsto (fun i => (fun w => (u i).val w)) l (𝓝 (fun w => z.val w)) :=
    tendsto_pi_nhds.mpr h
  exact ((PiLp.homeomorph 2 (fun _ : Word d m => WeakPartial.Scalar D)).symm.continuous.tendsto _).comp hp

theorem component_tendsto {u : ι → graph D m} {z : graph D m} (h : Tendsto u l (𝓝 z)) (w : Word d m) :
    Tendsto (fun i => (u i).val w) l (𝓝 (z.val w)) :=
  (((component D m w).comp (graph D m).subtypeL).continuous.tendsto z).comp h

end HotSpots.WeakArray
