import HotSpots.Sobolev.Cylinder.SlabReflectionTrace
import HotSpots.Sobolev.Cylinder.CylinderGraphReflection

noncomputable section
set_option autoImplicit false
open MeasureTheory Set Filter

namespace HotSpots.Cylinder

theorem slabTrace_graphReflection {n : ℕ} {A : ℝ} {B : Set (Space n)}
    (hA : 0 < A) (ho : IsOpen B) (hb : Bornology.IsBounded B) (hc : Convex ℝ B)
    (hn : B.Nonempty) (right : Bool) (u : Sobolev.graph (slab (-A) A B)) :
    slabTrace (neg_lt_self hA) ho hb hc hn right (graphReflection A B u) =
      slabTrace (neg_lt_self hA) ho hb hc hn (!right) u := by
  let T1 := (slabTrace (neg_lt_self hA) ho hb hc hn right).comp (graphReflection A B).toContinuousLinearMap
  let T2 := slabTrace (neg_lt_self hA) ho hb hc hn (!right)
  have heq : EqOn T1 T2 (Sobolev.smoothPairs (slab (-A) A B)) := by
    rintro v ⟨f, hf, hfs, _, rfl⟩
    have hrep := (graphReflection_scalar A B (Sobolev.ofHasH1Gradient hf)).trans
      ((reflection_preserving A B).quasiMeasurePreserving.ae_eq (Sobolev.scalar_ofHasH1Gradient hf))
    have h1 := slabTrace_of_continuous_rep (neg_lt_self hA) ho hb hc hn right _
      (hfs.continuous.comp (reflection n).continuous).continuousOn hrep
    have h2 := slabTrace_of_continuous_rep (neg_lt_self hA) ho hb hc hn (!right) _
      hfs.continuous.continuousOn (Sobolev.scalar_ofHasH1Gradient hf)
    have hend : -slabEndpoint (-A) A right = slabEndpoint (-A) A (!right) := by
      cases right <;> simp [slabEndpoint]
    simp only [Function.comp_apply, reflection_point, hend] at h1
    exact Lp.ext (h1.trans h2.symm)
  have hclosed := heq.of_subset_closure T1.continuous.continuousOn T2.continuous.continuousOn
    subset_closure (Subset.refl _)
  have hmem := Sobolev.ofHasH1Gradient_mem_closure_smoothPairs (slab_open ho) (slab_bounded hb)
    (slab_convex hc) (slab_nonempty (neg_lt_self hA) hn) (Sobolev.hasH1Gradient u)
  have hu : Sobolev.ofHasH1Gradient (Sobolev.hasH1Gradient u) = u :=
    Sobolev.scalarMap_injective (slab_open ho) (Lp.ext (Sobolev.scalar_ofHasH1Gradient (Sobolev.hasH1Gradient u)))
  rw [hu] at hmem
  exact hclosed hmem

end HotSpots.Cylinder
