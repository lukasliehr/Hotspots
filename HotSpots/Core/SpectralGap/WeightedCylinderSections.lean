import HotSpots.Sobolev.Cylinder.CylinderGeometry
import HotSpots.Sobolev.WeakGradient.WeightedSobolev
import HotSpots.Sobolev.Cylinder.L2Sections

/-! Actual weighted L2 functions have unweighted L2 representatives on
almost every axial cylinder fiber. -/

noncomputable section
set_option autoImplicit false
open MeasureTheory Set Filter

namespace HotSpots.Cylinder

theorem weighted_memLp_sections {n : ℕ} {A : ℝ} {B : Set (Space n)}
    {E : Type*} [NormedAddCommGroup E] (W : WeightedSobolev.Weight (domain A B))
    {F : Space (n + 1) → E} (hF : MemLp F 2 W.measure) :
    ∀ᵐ y ∂volume.restrict B, MemLp (fun x => F (point n (x, y))) 2 (volume.restrict (Ioo 0 A)) :=
  L2Sections.memLp_left_ae ((W.memLp_iff.mp hF).comp_measurePreserving (point_restrict A B))

theorem weighted_ae_sections {n : ℕ} {A : ℝ} {B : Set (Space n)} {E : Type*}
    (W : WeightedSobolev.Weight (domain A B)) {F G : Space (n + 1) → E}
    (h : F =ᵐ[W.measure] G) :
    ∀ᵐ y ∂volume.restrict B,
      (fun x => F (point n (x, y))) =ᵐ[volume.restrict (Ioo 0 A)] (fun x => G (point n (x, y))) := by
  have hp := (point_restrict A B).quasiMeasurePreserving.ae_eq (W.ae_iff.mp h)
  have hs := (Measure.measurePreserving_swap (μ := volume.restrict B)
    (ν := volume.restrict (Ioo 0 A))).quasiMeasurePreserving.ae_eq hp
  exact Measure.ae_ae_of_ae_prod hs

end HotSpots.Cylinder
