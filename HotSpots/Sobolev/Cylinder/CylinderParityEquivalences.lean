import HotSpots.Sobolev.Cylinder.CylinderExtensionInverse
import HotSpots.Sobolev.Cylinder.CylinderExtensionPairings

/-! Actual continuous linear equivalences between the half form spaces
and the full even/odd graphs. The inverse maps are restriction. -/

noncomputable section
set_option autoImplicit false
open MeasureTheory Set Filter

namespace HotSpots.Cylinder

variable {n : ℕ}

def evenFullSpace (A : ℝ) (B : Set (Space n)) : Submodule ℝ (Sobolev.graph (slab (-A) A B)) :=
  ((graphReflection A B).toContinuousLinearMap - ContinuousLinearMap.id ℝ _).ker

def oddFullSpace (A : ℝ) (B : Set (Space n)) : Submodule ℝ (Sobolev.graph (slab (-A) A B)) :=
  ((graphReflection A B).toContinuousLinearMap + ContinuousLinearMap.id ℝ _).ker

theorem mem_evenFullSpace (A : ℝ) (B : Set (Space n)) (u : Sobolev.graph (slab (-A) A B)) :
    u ∈ evenFullSpace A B ↔ graphReflection A B u = u := by
  change (graphReflection A B u - u = 0) ↔ _
  exact sub_eq_zero

theorem mem_oddFullSpace (A : ℝ) (B : Set (Space n)) (u : Sobolev.graph (slab (-A) A B)) :
    u ∈ oddFullSpace A B ↔ graphReflection A B u = -u := by
  change (graphReflection A B u + u = 0) ↔ _
  exact add_eq_zero_iff_eq_neg

variable {A : ℝ} {B : Set (Space n)} (hA : 0 < A) (ho : IsOpen B)
  (hb : Bornology.IsBounded B) (hc : Convex ℝ B) (hn : B.Nonempty)

def evenExtensionToSpace : Sobolev.graph (domain A B) →L[ℝ] evenFullSpace A B :=
  (evenExtension hA ho hb hc hn).codRestrict _ (fun u =>
    (mem_evenFullSpace A B _).mpr (evenExtension_reflection hA ho hb hc hn u))

def oddExtensionToSpace : halfZeroTrace hA ho hb hc hn →L[ℝ] oddFullSpace A B :=
  (oddExtension hA ho hb hc hn).codRestrict _ (fun u =>
    (mem_oddFullSpace A B _).mpr (oddExtension_reflection hA ho hb hc hn u))

def oddRestriction : oddFullSpace A B →L[ℝ] halfZeroTrace hA ho hb hc hn :=
  ((restrictPositive hA).comp (oddFullSpace A B).subtypeL).codRestrict _ (fun u =>
    odd_restriction_zero_trace hA ho hb hc hn u.val ((mem_oddFullSpace A B u.val).mp u.property))

def evenExtensionEquiv : Sobolev.graph (domain A B) ≃L[ℝ] evenFullSpace A B where
  toFun := evenExtensionToSpace hA ho hb hc hn
  invFun u := restrictPositive hA u.val
  map_add' := (evenExtensionToSpace hA ho hb hc hn).map_add
  map_smul' := (evenExtensionToSpace hA ho hb hc hn).map_smul
  left_inv u := restrict_evenExtension hA ho hb hc hn u
  right_inv u := Subtype.ext (evenExtension_restrict hA ho hb hc hn u.val
    ((mem_evenFullSpace A B u.val).mp u.property))
  continuous_toFun := (evenExtensionToSpace hA ho hb hc hn).continuous
  continuous_invFun := (restrictPositive hA).continuous.comp continuous_subtype_val

def oddExtensionEquiv : halfZeroTrace hA ho hb hc hn ≃L[ℝ] oddFullSpace A B where
  toFun := oddExtensionToSpace hA ho hb hc hn
  invFun := oddRestriction hA ho hb hc hn
  map_add' := (oddExtensionToSpace hA ho hb hc hn).map_add
  map_smul' := (oddExtensionToSpace hA ho hb hc hn).map_smul
  left_inv u := Subtype.ext (restrict_oddExtension hA ho hb hc hn u)
  right_inv u := Subtype.ext (oddExtension_restrict hA ho hb hc hn u.val
    ((mem_oddFullSpace A B u.val).mp u.property))
  continuous_toFun := (oddExtensionToSpace hA ho hb hc hn).continuous
  continuous_invFun := (oddRestriction hA ho hb hc hn).continuous

theorem evenExtensionEquiv_norm_sq (u : Sobolev.graph (domain A B)) :
    ‖evenExtensionEquiv hA ho hb hc hn u‖ ^ 2 = 2 * ‖u‖ ^ 2 :=
  evenExtension_norm_sq hA ho hb hc hn u

theorem oddExtensionEquiv_norm_sq (u : halfZeroTrace hA ho hb hc hn) :
    ‖oddExtensionEquiv hA ho hb hc hn u‖ ^ 2 = 2 * ‖u‖ ^ 2 :=
  oddExtension_norm_sq hA ho hb hc hn u

end HotSpots.Cylinder
