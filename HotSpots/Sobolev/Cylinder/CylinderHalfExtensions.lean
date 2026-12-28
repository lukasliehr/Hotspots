import HotSpots.Sobolev.Cylinder.SlabGraphRestriction
import HotSpots.Sobolev.Cylinder.HalfReflectionTrace

/-! Even extension of every half graph element and odd extension of the
actual zero-trace half graph, using the constructed gluing operator. -/

noncomputable section
set_option autoImplicit false
open MeasureTheory Set Filter

namespace HotSpots.Cylinder

variable {n : ℕ}

def evenPair (A : ℝ) (B : Set (Space n)) : Sobolev.graph (domain A B) →L[ℝ] SlabPair (-A) 0 A B :=
  (WithLp.prodContinuousLinearEquiv 2 ℝ _ _).symm.toContinuousLinearMap.comp
    ((reflectPositive A B).toContinuousLinearMap.prod (ContinuousLinearMap.id ℝ _))

def oddPair (A : ℝ) (B : Set (Space n)) : Sobolev.graph (domain A B) →L[ℝ] SlabPair (-A) 0 A B :=
  (WithLp.prodContinuousLinearEquiv 2 ℝ _ _).symm.toContinuousLinearMap.comp
    ((-(reflectPositive A B).toContinuousLinearMap).prod (ContinuousLinearMap.id ℝ _))

theorem evenPair_norm_sq (A : ℝ) (B : Set (Space n)) (u : Sobolev.graph (domain A B)) :
    ‖evenPair A B u‖ ^ 2 = 2 * ‖u‖ ^ 2 := by
  have h := WithLp.prod_norm_sq_eq_of_L2 (evenPair A B u)
  change ‖evenPair A B u‖ ^ 2 = ‖reflectPositive A B u‖ ^ 2 + ‖u‖ ^ 2 at h
  rw [(reflectPositive A B).norm_map] at h
  linarith

theorem oddPair_norm_sq (A : ℝ) (B : Set (Space n)) (u : Sobolev.graph (domain A B)) :
    ‖oddPair A B u‖ ^ 2 = 2 * ‖u‖ ^ 2 := by
  have h := WithLp.prod_norm_sq_eq_of_L2 (oddPair A B u)
  change ‖oddPair A B u‖ ^ 2 = ‖-reflectPositive A B u‖ ^ 2 + ‖u‖ ^ 2 at h
  conv at h =>
    rhs
    rw [norm_neg (reflectPositive A B u), (reflectPositive A B).norm_map u]
  linarith

variable {A : ℝ} {B : Set (Space n)} (hA : 0 < A) (ho : IsOpen B)
  (hb : Bornology.IsBounded B) (hc : Convex ℝ B) (hn : B.Nonempty)

def halfZeroTrace : Submodule ℝ (Sobolev.graph (domain A B)) :=
  LinearMap.ker (trace hA ho hb hc hn false).toLinearMap

theorem mem_halfZeroTrace (u : Sobolev.graph (domain A B)) :
    u ∈ halfZeroTrace hA ho hb hc hn ↔ trace hA ho hb hc hn false u = 0 := Iff.rfl

theorem evenPair_matching (u : Sobolev.graph (domain A B)) :
    evenPair A B u ∈ matchingSlabs (neg_lt_zero.mpr hA) hA ho hb hc hn := by
  rw [mem_matchingSlabs]
  exact slabTrace_reflectPositive hA ho hb hc hn u

theorem oddPair_matching (u : halfZeroTrace hA ho hb hc hn) :
    oddPair A B u.val ∈ matchingSlabs (neg_lt_zero.mpr hA) hA ho hb hc hn := by
  rw [mem_matchingSlabs]
  change slabTrace (neg_lt_zero.mpr hA) ho hb hc hn true (-reflectPositive A B u.val) =
    slabTrace hA ho hb hc hn false u.val
  rw [map_neg, slabTrace_reflectPositive hA ho hb hc hn u.val, slabTrace_zero]
  rw [(mem_halfZeroTrace hA ho hb hc hn u.val).mp u.property, neg_zero]

def evenCompatible : Sobolev.graph (domain A B) →L[ℝ] matchingSlabs (neg_lt_zero.mpr hA) hA ho hb hc hn :=
  (evenPair A B).codRestrict _ (evenPair_matching hA ho hb hc hn)

def oddCompatible : halfZeroTrace hA ho hb hc hn →L[ℝ] matchingSlabs (neg_lt_zero.mpr hA) hA ho hb hc hn :=
  ((oddPair A B).comp (halfZeroTrace hA ho hb hc hn).subtypeL).codRestrict _ (oddPair_matching hA ho hb hc hn)

def evenExtension : Sobolev.graph (domain A B) →L[ℝ] Sobolev.graph (slab (-A) A B) :=
  (glueSlabs (neg_lt_zero.mpr hA) hA ho hb hc hn).toContinuousLinearMap.comp (evenCompatible hA ho hb hc hn)

def oddExtension : halfZeroTrace hA ho hb hc hn →L[ℝ] Sobolev.graph (slab (-A) A B) :=
  (glueSlabs (neg_lt_zero.mpr hA) hA ho hb hc hn).toContinuousLinearMap.comp (oddCompatible hA ho hb hc hn)

theorem restrict_evenExtension (u : Sobolev.graph (domain A B)) :
    Sobolev.restrict (slab_mono (a := 0) (b := A) (c := -A) (e := A) (by linarith) le_rfl)
      (evenExtension hA ho hb hc hn u) = u :=
  restrict_glueSlabs_right (neg_lt_zero.mpr hA) hA ho hb hc hn (evenCompatible hA ho hb hc hn u)

theorem restrict_oddExtension (u : halfZeroTrace hA ho hb hc hn) :
    Sobolev.restrict (slab_mono (a := 0) (b := A) (c := -A) (e := A) (by linarith) le_rfl)
      (oddExtension hA ho hb hc hn u) = u.val :=
  restrict_glueSlabs_right (neg_lt_zero.mpr hA) hA ho hb hc hn (oddCompatible hA ho hb hc hn u)

theorem restrict_evenExtension_left (u : Sobolev.graph (domain A B)) :
    Sobolev.restrict (slab_mono (a := -A) (b := 0) (c := -A) (e := A) le_rfl hA.le)
      (evenExtension hA ho hb hc hn u) = reflectPositive A B u :=
  restrict_glueSlabs_left (neg_lt_zero.mpr hA) hA ho hb hc hn (evenCompatible hA ho hb hc hn u)

theorem restrict_oddExtension_left (u : halfZeroTrace hA ho hb hc hn) :
    Sobolev.restrict (slab_mono (a := -A) (b := 0) (c := -A) (e := A) le_rfl hA.le)
      (oddExtension hA ho hb hc hn u) = -reflectPositive A B u.val :=
  restrict_glueSlabs_left (neg_lt_zero.mpr hA) hA ho hb hc hn (oddCompatible hA ho hb hc hn u)

theorem evenExtension_norm_sq (u : Sobolev.graph (domain A B)) :
    ‖evenExtension hA ho hb hc hn u‖ ^ 2 = 2 * ‖u‖ ^ 2 := by
  change ‖glueSlabs (neg_lt_zero.mpr hA) hA ho hb hc hn (evenCompatible hA ho hb hc hn u)‖ ^ 2 = _
  rw [(glueSlabs (neg_lt_zero.mpr hA) hA ho hb hc hn).norm_map]
  exact evenPair_norm_sq A B u

theorem oddExtension_norm_sq (u : halfZeroTrace hA ho hb hc hn) :
    ‖oddExtension hA ho hb hc hn u‖ ^ 2 = 2 * ‖u‖ ^ 2 := by
  change ‖glueSlabs (neg_lt_zero.mpr hA) hA ho hb hc hn (oddCompatible hA ho hb hc hn u)‖ ^ 2 = _
  rw [(glueSlabs (neg_lt_zero.mpr hA) hA ho hb hc hn).norm_map]
  exact oddPair_norm_sq A B u.val

end HotSpots.Cylinder
