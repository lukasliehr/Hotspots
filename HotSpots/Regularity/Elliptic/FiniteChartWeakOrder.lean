import HotSpots.Regularity.Extension.FiniteBoxChartCover
import HotSpots.Regularity.Elliptic.RawWeakOrder

/-! Actual finite local arrays on the finite chart cover assemble to a
global weak array, by the proved local extensions and smooth partition. -/
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 800000
set_option synthInstance.maxHeartbeats 200000
open MeasureTheory Set Filter

namespace HotSpots.FiniteBoxChartCover
variable {n m : ℕ} {ι : Type*} [Fintype ι] {D : Set (Space (n + 1))}

theorem rawOrder_of_charts (C : FiniteBoxChartCover ι n D)
    (hD : IsOpen D) (hbD : Bornology.IsBounded D) {f : Space (n + 1) → ℝ}
    (hlocal : ∀ i, WeakArray.RawOrder (C.outer i) m (f ∘ (C.coordinate i).homeomorph)) :
    WeakArray.RawOrder D m f := by
  choose u hu using hlocal
  let U : WeakArray.ChartArrays C.outer m := WithLp.toLp 2 u
  have hrep : C.Represents U f := fun i => hu i
  obtain ⟨φ, hφ, _, hone⟩ := exists_finite_smooth_partition hbD.isCompact_closure
    C.patch C.patch_open C.patch_bounded C.cover
  obtain ⟨E⟩ := C.local_extensions (m := m)
  let V := WeakArray.chartAssembly E φ U
  have hv : WeakArray.scalarMap univ m V =ᵐ[volume.restrict D] f :=
    WeakArray.chartAssembly_agreement hD E C.patch_open C.patch_inside φ hφ
      (fun x hx => hone x (subset_closure hx)) U (C.represents_on_patch U hrep)
  refine ⟨WeakArray.restrict (subset_univ D) V, ?_⟩
  exact (WeakArray.restrict_component_ae (subset_univ D) V (WeakArray.root (n + 1) m)).trans hv

end HotSpots.FiniteBoxChartCover
