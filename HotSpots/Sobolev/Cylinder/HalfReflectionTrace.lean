import HotSpots.Sobolev.Cylinder.SlabReflectionTrace
import HotSpots.Sobolev.Cylinder.SmoothGraphExtensionality

/-! Reflection from the canonical positive half and its interface trace.
The translated slab trace agrees with the original canonical trace at zero. -/

noncomputable section
set_option autoImplicit false
open MeasureTheory Set Filter

namespace HotSpots.Cylinder

variable {n : ℕ}

def reflectPositive (A : ℝ) (B : Set (Space n)) :
    Sobolev.graph (domain A B) →ₗᵢ[ℝ] Sobolev.graph (slab (-A) 0 B) :=
  Sobolev.orthogonalTo (reflection n) _ _ (reflection_half A B)

theorem reflection_positive_preserving (A : ℝ) (B : Set (Space n)) :
    MeasurePreserving (reflection n) (volume.restrict (slab (-A) 0 B)) (volume.restrict (domain A B)) := by
  simpa only [reflection_half] using Orthogonal.preserving (reflection n) (domain A B)

theorem reflectPositive_scalar (A : ℝ) (B : Set (Space n)) (u : Sobolev.graph (domain A B)) :
    Sobolev.scalarMap (slab (-A) 0 B) (reflectPositive A B u) =ᵐ[volume.restrict (slab (-A) 0 B)]
      (fun z => Sobolev.scalarMap (domain A B) u (reflection n z)) :=
  Sobolev.orthogonalTo_scalar (reflection n) _ _ (reflection_half A B) u

theorem reflectPositive_gradient (A : ℝ) (B : Set (Space n)) (u : Sobolev.graph (domain A B)) :
    Sobolev.gradientMap (slab (-A) 0 B) (reflectPositive A B u) =ᵐ[volume.restrict (slab (-A) 0 B)]
      (fun z => reflection n (Sobolev.gradientMap (domain A B) u (reflection n z))) := by
  simpa only [reflection_symm, reflectPositive] using
    Sobolev.orthogonalTo_gradient (reflection n) _ _ (reflection_half A B) u

theorem reflectPositive_energy (A : ℝ) (B : Set (Space n)) (u v : Sobolev.graph (domain A B)) :
    Sobolev.energy (reflectPositive A B u) (reflectPositive A B v) = Sobolev.energy u v :=
  Sobolev.orthogonalTo_energy (reflection n) _ _ (reflection_half A B) u v

theorem reflectPositive_scalar_inner (A : ℝ) (B : Set (Space n)) (u v : Sobolev.graph (domain A B)) :
    inner ℝ (Sobolev.scalarMap _ (reflectPositive A B u)) (Sobolev.scalarMap _ (reflectPositive A B v)) =
      inner ℝ (Sobolev.scalarMap _ u) (Sobolev.scalarMap _ v) :=
  Sobolev.orthogonalTo_scalar_inner (reflection n) _ _ (reflection_half A B) u v

variable {A : ℝ} {B : Set (Space n)} (hA : 0 < A) (ho : IsOpen B)
  (hb : Bornology.IsBounded B) (hc : Convex ℝ B) (hn : B.Nonempty)

theorem slabTrace_reflectPositive (u : Sobolev.graph (domain A B)) :
    slabTrace (neg_lt_zero.mpr hA) ho hb hc hn true (reflectPositive A B u) =
      slabTrace hA ho hb hc hn false u := by
  let T : Sobolev.graph (domain A B) →L[ℝ] Lp ℝ 2 (volume.restrict B) :=
    (slabTrace (neg_lt_zero.mpr hA) ho hb hc hn true).comp (reflectPositive A B).toContinuousLinearMap
  let R : Sobolev.graph (domain A B) →L[ℝ] Lp ℝ 2 (volume.restrict B) := slabTrace hA ho hb hc hn false
  apply Sobolev.continuous_ext_of_smoothPairs (domain_open ho) (domain_bounded hb)
    (domain_convex hc) (domain_nonempty hA hn) T.continuous R.continuous _ u
  rintro v ⟨f, hf, hfs, hcompact, rfl⟩
  have hrep := (reflectPositive_scalar A B (Sobolev.ofHasH1Gradient hf)).trans
    ((reflection_positive_preserving A B).quasiMeasurePreserving.ae_eq (Sobolev.scalar_ofHasH1Gradient hf))
  have hl := slabTrace_of_continuous_rep (neg_lt_zero.mpr hA) ho hb hc hn true _
    (hfs.continuous.comp (reflection n).continuous).continuousOn hrep
  have hr := slabTrace_of_continuous_rep hA ho hb hc hn false _ hfs.continuous.continuousOn
    (Sobolev.scalar_ofHasH1Gradient hf)
  apply Lp.ext
  simp only [slabEndpoint, Bool.false_eq_true, ↓reduceIte, Function.comp_apply, reflection_point, neg_zero] at hl hr
  exact hl.trans hr.symm

theorem slabTrace_zero (right : Bool) (u : Sobolev.graph (domain A B)) :
    slabTrace hA ho hb hc hn right u = trace hA ho hb hc hn right u := by
  apply Sobolev.continuous_ext_of_smoothPairs (domain_open ho) (domain_bounded hb)
    (domain_convex hc) (domain_nonempty hA hn)
    (slabTrace hA ho hb hc hn right).continuous (trace hA ho hb hc hn right).continuous _ u
  rintro v ⟨f, hf, hfs, hcompact, rfl⟩
  have hl := slabTrace_of_continuous_rep hA ho hb hc hn right _ hfs.continuous.continuousOn
    (Sobolev.scalar_ofHasH1Gradient hf)
  have hr := trace_of_continuous_rep hA ho hb hc hn right _ hfs.continuous.continuousOn
    (Sobolev.scalar_ofHasH1Gradient hf)
  have he : slabEndpoint 0 A right = endpoint A right := by cases right <;> rfl
  rw [he] at hl
  exact Lp.ext (hl.trans hr.symm)

theorem weightedSlabTrace_zero (W : WeightedSobolev.Weight (domain A B)) (right : Bool)
    (u : WeightedSobolev.graph W) :
    weightedSlabTrace hA ho hb hc hn right W u = weightedTrace hA ho hb hc hn W right u :=
  slabTrace_zero hA ho hb hc hn right (WeightedSobolev.toBaseGraph W u)

end HotSpots.Cylinder
