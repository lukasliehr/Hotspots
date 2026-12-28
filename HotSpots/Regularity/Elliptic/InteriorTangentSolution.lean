import HotSpots.Regularity.Elliptic.InteriorTangentSourceOrder
import HotSpots.Regularity.Elliptic.InteriorTangentEquation
import HotSpots.Regularity.Elliptic.InteriorPDERestriction

/-! The corresponding interior argument uses compact H1 tests and all
coordinate directions on the full box. -/
noncomputable section
set_option autoImplicit false
open MeasureTheory Set Filter
open scoped ContDiff

namespace HotSpots.InteriorPDE
open Rectangles WeakArray
variable {n m : ℕ} {r R : ℝ} {A : Coefficients n R}

theorem Solution.exists_tangent_solution (z : Solution A) (hA : ContDiff ℝ ∞ A.matrix)
    (hr : 0 < r) (hrR : r < R)
    (hf : RawOrder (interiorBox n R) (m + 1) z.f)
    (hu : ∀ j, RawOrder (interiorBox n R) (m + 1) (z.component j))
    (hG : ∀ i, RawOrder (interiorBox n R) (m + 2) (z.sourceComponent i))
    (a : Fin (n + 1)) :
    ∃ w : Solution (A.restrict hrR.le), w.u = z.component a ∧
      RawOrder (interiorBox n r) m w.f ∧ ∀ i, RawOrder (interiorBox n r) (m + 1) (w.sourceComponent i) := by
  choose H hH using fun j => ((hu j).mono (show 1 ≤ m + 1 by omega)).exists_gradient
  obtain ⟨Df, hDf⟩ := (hf.mono (show 1 ≤ m + 1 by omega)).exists_gradient
  have hs := z.tangentSource_order hA (le_refl R) hu hG a
  have hsub : interiorBox n r ⊆ interiorBox n R := box_subset (interiorLower_antitone hrR.le) (fun _ => hrR.le)
  have hsr := fun i => (hs i).restrict hsub
  choose DG hDG using fun i => ((hsr i).mono (show 1 ≤ m + 1 by omega)).exists_gradient
  have hfa := (hf.partial (interiorBox_open n R) a (hDf.weakPartial (EuclideanSpace.single a 1))).restrict hsub
  let w : Solution (A.restrict hrR.le) := {
    u := z.component a
    Du := H a
    f := fun x => inner ℝ (Df x) (EuclideanSpace.single a 1)
    G := z.tangentSource a
    DG := fun i => DG i
    weak := (hH a).restrict hsub
    source := hfa.memLp
    vector := (z.tangentSource_memLp a).mono_measure (Measure.restrict_mono_set volume hsub)
    vector_weak := hDG
    equation := z.tangent_equation hH hDf hr hrR a }
  exact ⟨w, rfl, hfa, hsr⟩

end HotSpots.InteriorPDE
