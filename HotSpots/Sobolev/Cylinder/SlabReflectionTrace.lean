import HotSpots.Sobolev.Cylinder.CylinderReflection
import HotSpots.Ratio.SobolevOrthogonal
import HotSpots.Sobolev.Cylinder.SlabTrace

/-! Reflection transports the constructed endpoint traces, proved first
on smooth pairs and then on the full Sobolev graph by density. -/

noncomputable section
set_option autoImplicit false
open MeasureTheory Set Filter

namespace HotSpots.Cylinder

variable {n : ℕ}

def reflectSlab (a b : ℝ) (B : Set (Space n)) :
    Sobolev.graph (slab a b B) →ₗᵢ[ℝ] Sobolev.graph (slab (-b) (-a) B) :=
  Sobolev.orthogonalTo (reflection n) _ _ (reflection_slab a b B)

theorem reflectSlab_scalar (a b : ℝ) (B : Set (Space n)) (u : Sobolev.graph (slab a b B)) :
    Sobolev.scalarMap (slab (-b) (-a) B) (reflectSlab a b B u) =ᵐ[volume.restrict (slab (-b) (-a) B)]
      (fun z => Sobolev.scalarMap (slab a b B) u (reflection n z)) :=
  Sobolev.orthogonalTo_scalar (reflection n) _ _ (reflection_slab a b B) u

theorem reflectSlab_gradient (a b : ℝ) (B : Set (Space n)) (u : Sobolev.graph (slab a b B)) :
    Sobolev.gradientMap (slab (-b) (-a) B) (reflectSlab a b B u) =ᵐ[volume.restrict (slab (-b) (-a) B)]
      (fun z => reflection n (Sobolev.gradientMap (slab a b B) u (reflection n z))) := by
  simpa only [reflection_symm, reflectSlab] using
    Sobolev.orthogonalTo_gradient (reflection n) _ _ (reflection_slab a b B) u

theorem reflectSlab_energy (a b : ℝ) (B : Set (Space n)) (u v : Sobolev.graph (slab a b B)) :
    Sobolev.energy (reflectSlab a b B u) (reflectSlab a b B v) = Sobolev.energy u v :=
  Sobolev.orthogonalTo_energy (reflection n) _ _ (reflection_slab a b B) u v

theorem slabEndpoint_reflection (a b : ℝ) (right : Bool) :
    - slabEndpoint (-b) (-a) right = slabEndpoint a b (!right) := by
  cases right <;> simp [slabEndpoint]

variable {a b : ℝ} {B : Set (Space n)} (hab : a < b) (ho : IsOpen B)
  (hb : Bornology.IsBounded B) (hc : Convex ℝ B) (hn : B.Nonempty) (right : Bool)

theorem slabTrace_reflect (u : Sobolev.graph (slab a b B)) :
    slabTrace (neg_lt_neg hab) ho hb hc hn right (reflectSlab a b B u) =
      slabTrace hab ho hb hc hn (!right) u := by
  let Tleft : Sobolev.graph (slab a b B) →L[ℝ] Lp ℝ 2 (volume.restrict B) :=
    (slabTrace (neg_lt_neg hab) ho hb hc hn right).comp (reflectSlab a b B).toContinuousLinearMap
  let Tright : Sobolev.graph (slab a b B) →L[ℝ] Lp ℝ 2 (volume.restrict B) :=
    slabTrace hab ho hb hc hn (!right)
  have heq : EqOn Tleft Tright (Sobolev.smoothPairs (slab a b B)) := by
    rintro v ⟨f, hf, hfs, hcompact, rfl⟩
    have hrep : Sobolev.scalarMap (slab (-b) (-a) B) (reflectSlab a b B (Sobolev.ofHasH1Gradient hf))
        =ᵐ[volume.restrict (slab (-b) (-a) B)] (fun z => f (reflection n z)) :=
      (reflectSlab_scalar a b B _).trans
        ((reflection_slab_preserving a b B).quasiMeasurePreserving.ae_eq
          (Sobolev.scalar_ofHasH1Gradient hf))
    have hl := slabTrace_of_continuous_rep (neg_lt_neg hab) ho hb hc hn right _
      (hfs.continuous.comp (reflection n).continuous).continuousOn hrep
    have hr := slabTrace_of_continuous_rep hab ho hb hc hn (!right) _ hfs.continuous.continuousOn
      (Sobolev.scalar_ofHasH1Gradient hf)
    apply Lp.ext
    change slabTrace (neg_lt_neg hab) ho hb hc hn right (reflectSlab a b B (Sobolev.ofHasH1Gradient hf))
      =ᵐ[volume.restrict B] slabTrace hab ho hb hc hn (!right) (Sobolev.ofHasH1Gradient hf)
    simp only [Function.comp_apply, reflection_point, slabEndpoint_reflection] at hl
    exact hl.trans hr.symm
  have heqcl : EqOn Tleft Tright (closure (Sobolev.smoothPairs (slab a b B))) :=
    heq.of_subset_closure Tleft.continuous.continuousOn Tright.continuous.continuousOn
      subset_closure (Subset.refl _)
  have hmem := Sobolev.ofHasH1Gradient_mem_closure_smoothPairs (slab_open ho) (slab_bounded hb)
    (slab_convex hc) (slab_nonempty hab hn) (Sobolev.hasH1Gradient u)
  have hu : Sobolev.ofHasH1Gradient (Sobolev.hasH1Gradient u) = u :=
    Sobolev.scalarMap_injective (slab_open ho) (Lp.ext (Sobolev.scalar_ofHasH1Gradient (Sobolev.hasH1Gradient u)))
  rw [hu] at hmem
  exact heqcl hmem

end HotSpots.Cylinder
