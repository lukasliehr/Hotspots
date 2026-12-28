import HotSpots.Sobolev.Cylinder.SlabGluingTests
import HotSpots.Sobolev.Cylinder.DirectionalWeakTest
import HotSpots.Sobolev.Cylinder.SlabInterfaceNecessity

/-! Actual weak pairs on two cylinder halves glue exactly when the
constructed interface traces agree. No regularity at the interface is assumed. -/

noncomputable section
set_option autoImplicit false
open MeasureTheory Set Filter
open scoped ContDiff

namespace HotSpots.Cylinder

variable {n : ℕ} {a c b : ℝ} {B : Set (Space n)} (hac : a < c) (hcb : c < b)
  (ho : IsOpen B) (hb : Bornology.IsBounded B) (hc : Convex ℝ B) (hn : B.Nonempty)
  {f : Space (n + 1) → ℝ} {G : Space (n + 1) → Space (n + 1)}
  (hfL : HasH1Gradient (slab a c B) f G) (hfR : HasH1Gradient (slab c b B) f G)

theorem hasH1Gradient_glue
    (ht : slabTrace hac ho hb hc hn true (Sobolev.ofHasH1Gradient hfL) =
      slabTrace hcb ho hb hc hn false (Sobolev.ofHasH1Gradient hfR)) : HasH1Gradient (slab a b B) f G := by
  have hF : MemLp f 2 (volume.restrict (slab a b B)) := slab_memLp_of_halves hac.le hcb.le hfL.1 hfR.1
  have hG : MemLp G 2 (volume.restrict (slab a b B)) := slab_memLp_of_halves hac.le hcb.le hfL.2.1 hfR.2.1
  refine ⟨hF, hG, ?_⟩
  intro φ hφ hcompact hs v
  apply weak_test_of_axial_transverse hF hG hφ hcompact _ _ v
  · exact slab_glued_axial_test hac hcb ho hb hc hn hfL hfR ht hφ hcompact hs
  · intro w hw
    exact slab_glued_transverse_test hac hcb ho hfL hfR hφ hcompact hs w hw

theorem hasH1Gradient_glue_iff : HasH1Gradient (slab a b B) f G ↔
    slabTrace hac ho hb hc hn true (Sobolev.ofHasH1Gradient hfL) =
      slabTrace hcb ho hb hc hn false (Sobolev.ofHasH1Gradient hfR) := by
  constructor
  · intro hf
    have h := slab_interface_traces hac hcb ho hb hc hn (Sobolev.ofHasH1Gradient hf)
    rw [Sobolev.restrict_ofHasH1Gradient, Sobolev.restrict_ofHasH1Gradient] at h
    exact h
  · exact hasH1Gradient_glue hac hcb ho hb hc hn hfL hfR

theorem hasWeightedH1Gradient_glue_iff (W : WeightedSobolev.Weight (slab a b B)) :
    WeightedSobolev.HasWeightedH1Gradient W f G ↔
      slabTrace hac ho hb hc hn true (Sobolev.ofHasH1Gradient hfL) =
        slabTrace hcb ho hb hc hn false (Sobolev.ofHasH1Gradient hfR) :=
  (WeightedSobolev.hasWeightedH1Gradient_iff W).trans (hasH1Gradient_glue_iff hac hcb ho hb hc hn hfL hfR)

end HotSpots.Cylinder
