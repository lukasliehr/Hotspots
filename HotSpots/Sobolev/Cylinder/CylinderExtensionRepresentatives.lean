import HotSpots.Sobolev.Cylinder.CylinderHalfExtensions

/-! The actual extension maps have the expected scalar and gradient
representatives on both halves, with the transverse and axial signs retained. -/

noncomputable section
set_option autoImplicit false
open MeasureTheory Set Filter

namespace HotSpots.Sobolev

theorem scalar_neg_ae {d : ℕ} {K : Set (Space d)} (u : graph K) :
    scalarMap K (-u) =ᵐ[volume.restrict K] (fun z => - scalarMap K u z) := by
  rw [map_neg]
  exact Lp.coeFn_neg (scalarMap K u)

theorem gradient_neg_ae {d : ℕ} {K : Set (Space d)} (u : graph K) :
    gradientMap K (-u) =ᵐ[volume.restrict K] (fun z => - gradientMap K u z) := by
  rw [map_neg]
  exact Lp.coeFn_neg (gradientMap K u)

end HotSpots.Sobolev

namespace HotSpots.Cylinder

variable {n : ℕ} {A : ℝ} {B : Set (Space n)} (hA : 0 < A) (ho : IsOpen B)
  (hb : Bornology.IsBounded B) (hc : Convex ℝ B) (hn : B.Nonempty)

theorem evenExtension_scalar_right (u : Sobolev.graph (domain A B)) :
    Sobolev.scalarMap _ (evenExtension hA ho hb hc hn u) =ᵐ[volume.restrict (domain A B)]
      Sobolev.scalarMap _ u :=
  glueSlabs_scalar_right_ae (neg_lt_zero.mpr hA) hA ho hb hc hn (evenCompatible hA ho hb hc hn u)

theorem evenExtension_gradient_right (u : Sobolev.graph (domain A B)) :
    Sobolev.gradientMap _ (evenExtension hA ho hb hc hn u) =ᵐ[volume.restrict (domain A B)]
      Sobolev.gradientMap _ u :=
  glueSlabs_gradient_right_ae (neg_lt_zero.mpr hA) hA ho hb hc hn (evenCompatible hA ho hb hc hn u)

theorem evenExtension_scalar_left (u : Sobolev.graph (domain A B)) :
    Sobolev.scalarMap _ (evenExtension hA ho hb hc hn u) =ᵐ[volume.restrict (slab (-A) 0 B)]
      (fun z => Sobolev.scalarMap _ u (reflection n z)) :=
  (glueSlabs_scalar_left_ae (neg_lt_zero.mpr hA) hA ho hb hc hn (evenCompatible hA ho hb hc hn u)).trans
    (reflectPositive_scalar A B u)

theorem evenExtension_gradient_left (u : Sobolev.graph (domain A B)) :
    Sobolev.gradientMap _ (evenExtension hA ho hb hc hn u) =ᵐ[volume.restrict (slab (-A) 0 B)]
      (fun z => reflection n (Sobolev.gradientMap _ u (reflection n z))) :=
  (glueSlabs_gradient_left_ae (neg_lt_zero.mpr hA) hA ho hb hc hn (evenCompatible hA ho hb hc hn u)).trans
    (reflectPositive_gradient A B u)

theorem oddExtension_scalar_right (u : halfZeroTrace hA ho hb hc hn) :
    Sobolev.scalarMap _ (oddExtension hA ho hb hc hn u) =ᵐ[volume.restrict (domain A B)]
      Sobolev.scalarMap _ u.val :=
  glueSlabs_scalar_right_ae (neg_lt_zero.mpr hA) hA ho hb hc hn (oddCompatible hA ho hb hc hn u)

theorem oddExtension_gradient_right (u : halfZeroTrace hA ho hb hc hn) :
    Sobolev.gradientMap _ (oddExtension hA ho hb hc hn u) =ᵐ[volume.restrict (domain A B)]
      Sobolev.gradientMap _ u.val :=
  glueSlabs_gradient_right_ae (neg_lt_zero.mpr hA) hA ho hb hc hn (oddCompatible hA ho hb hc hn u)

theorem oddExtension_scalar_left (u : halfZeroTrace hA ho hb hc hn) :
    Sobolev.scalarMap _ (oddExtension hA ho hb hc hn u) =ᵐ[volume.restrict (slab (-A) 0 B)]
      (fun z => - Sobolev.scalarMap _ u.val (reflection n z)) := by
  apply (glueSlabs_scalar_left_ae (neg_lt_zero.mpr hA) hA ho hb hc hn (oddCompatible hA ho hb hc hn u)).trans
  exact (Sobolev.scalar_neg_ae (reflectPositive A B u.val)).trans
    ((reflectPositive_scalar A B u.val).fun_comp Neg.neg)

theorem oddExtension_gradient_left (u : halfZeroTrace hA ho hb hc hn) :
    Sobolev.gradientMap _ (oddExtension hA ho hb hc hn u) =ᵐ[volume.restrict (slab (-A) 0 B)]
      (fun z => - reflection n (Sobolev.gradientMap _ u.val (reflection n z))) := by
  apply (glueSlabs_gradient_left_ae (neg_lt_zero.mpr hA) hA ho hb hc hn (oddCompatible hA ho hb hc hn u)).trans
  exact (Sobolev.gradient_neg_ae (reflectPositive A B u.val)).trans
    ((reflectPositive_gradient A B u.val).fun_comp Neg.neg)

end HotSpots.Cylinder
