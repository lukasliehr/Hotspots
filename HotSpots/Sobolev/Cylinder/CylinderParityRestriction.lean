import HotSpots.Sobolev.Cylinder.CylinderExtensionParity

/-! Restriction of an odd full graph element has the actual zero
interface trace. Reflection relates its negative half to its positive half. -/

noncomputable section
set_option autoImplicit false
open MeasureTheory Set Filter

namespace HotSpots.RealModule

theorem zero_of_neg_eq_self {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] (x : E)
    (hx : -x = x) : x = 0 := by
  have hz : (2 : ℝ) • x = 0 := by
    calc
      _ = x + x := two_smul ℝ x
      _ = -x + x := congrArg (fun z => z + x) hx.symm
      _ = 0 := neg_add_cancel x
  exact (smul_eq_zero.mp hz).resolve_left (by norm_num)

end HotSpots.RealModule

namespace HotSpots.Cylinder

variable {n : ℕ} {A : ℝ} {B : Set (Space n)} (hA : 0 < A)

def restrictPositive : Sobolev.graph (slab (-A) A B) →L[ℝ] Sobolev.graph (domain A B) :=
  Sobolev.restrict (slab_mono (a := 0) (b := A) (c := -A) (e := A) (neg_nonpos.mpr hA.le) le_rfl)

def restrictNegative : Sobolev.graph (slab (-A) A B) →L[ℝ] Sobolev.graph (slab (-A) 0 B) :=
  Sobolev.restrict (slab_mono (a := -A) (b := 0) (c := -A) (e := A) le_rfl hA.le)

theorem restrictPositive_scalar (u : Sobolev.graph (slab (-A) A B)) :
    Sobolev.scalarMap _ (restrictPositive hA u) =ᵐ[volume.restrict (domain A B)] Sobolev.scalarMap _ u :=
  Sobolev.restrict_scalar _ u

theorem restrictNegative_scalar (u : Sobolev.graph (slab (-A) A B)) :
    Sobolev.scalarMap _ (restrictNegative hA u) =ᵐ[volume.restrict (slab (-A) 0 B)] Sobolev.scalarMap _ u :=
  Sobolev.restrict_scalar _ u

theorem restrictNegative_reflection (ho : IsOpen B) (u : Sobolev.graph (slab (-A) A B)) :
    restrictNegative hA (graphReflection A B u) = reflectPositive A B (restrictPositive hA u) := by
  apply Sobolev.scalarMap_injective (slab_open ho)
  apply Lp.ext
  have hj := (graphReflection_scalar A B u).filter_mono
    (ae_mono (Measure.restrict_mono (slab_mono (a := -A) (b := 0) (c := -A) (e := A) le_rfl hA.le) le_rfl))
  have hr := (reflection_positive_preserving A B).quasiMeasurePreserving.ae_eq (restrictPositive_scalar hA u)
  exact (restrictNegative_scalar hA (graphReflection A B u)).trans
    (hj.trans (hr.symm.trans (reflectPositive_scalar A B (restrictPositive hA u)).symm))

theorem restrictNegative_of_even (ho : IsOpen B) (u : Sobolev.graph (slab (-A) A B))
    (hu : graphReflection A B u = u) :
    restrictNegative hA u = reflectPositive A B (restrictPositive hA u) := by
  have h := restrictNegative_reflection hA ho u
  rwa [hu] at h

theorem restrictNegative_of_odd (ho : IsOpen B) (u : Sobolev.graph (slab (-A) A B))
    (hu : graphReflection A B u = -u) :
    restrictNegative hA u = - reflectPositive A B (restrictPositive hA u) := by
  have h : reflectPositive A B (restrictPositive hA u) = - restrictNegative hA u :=
    (restrictNegative_reflection hA ho u).symm.trans
      ((congrArg (restrictNegative hA) hu).trans ((restrictNegative hA).map_neg u))
  calc
    _ = -(- restrictNegative hA u) := (neg_neg _).symm
    _ = _ := congrArg Neg.neg h.symm

variable (ho : IsOpen B) (hb : Bornology.IsBounded B) (hc : Convex ℝ B) (hn : B.Nonempty)

theorem negative_reflected_trace (u : Sobolev.graph (domain A B)) :
    slabTrace (neg_lt_zero.mpr hA) ho hb hc hn true (-reflectPositive A B u) =
      - trace hA ho hb hc hn false u :=
  ((slabTrace (neg_lt_zero.mpr hA) ho hb hc hn true).map_neg (reflectPositive A B u)).trans
    (congrArg Neg.neg ((slabTrace_reflectPositive hA ho hb hc hn u).trans
      (slabTrace_zero hA ho hb hc hn false u)))

theorem odd_restriction_zero_trace (u : Sobolev.graph (slab (-A) A B))
    (hu : graphReflection A B u = -u) : restrictPositive hA u ∈ halfZeroTrace hA ho hb hc hn := by
  apply (mem_halfZeroTrace hA ho hb hc hn _).mpr
  apply RealModule.zero_of_neg_eq_self
  calc
    _ = slabTrace (neg_lt_zero.mpr hA) ho hb hc hn true (-reflectPositive A B (restrictPositive hA u)) :=
      (negative_reflected_trace hA ho hb hc hn (restrictPositive hA u)).symm
    _ = slabTrace (neg_lt_zero.mpr hA) ho hb hc hn true (restrictNegative hA u) :=
      congrArg (slabTrace (neg_lt_zero.mpr hA) ho hb hc hn true) (restrictNegative_of_odd hA ho u hu).symm
    _ = slabTrace hA ho hb hc hn false (restrictPositive hA u) :=
      slab_interface_traces (neg_lt_zero.mpr hA) hA ho hb hc hn u
    _ = _ := slabTrace_zero hA ho hb hc hn false (restrictPositive hA u)

def restrictOdd (u : Sobolev.graph (slab (-A) A B)) (hu : graphReflection A B u = -u) :
    halfZeroTrace hA ho hb hc hn := ⟨restrictPositive hA u, odd_restriction_zero_trace hA ho hb hc hn u hu⟩

end HotSpots.Cylinder
