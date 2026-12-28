import HotSpots.Sobolev.Cylinder.CylinderWeightedExtensions
import HotSpots.Core.SpectralGap.WeightedSubsetRepresentatives

/-! Representative formulas for the actual weighted even and odd
extensions. The weights on all three cylinders can be chosen independently. -/

noncomputable section
set_option autoImplicit false
open MeasureTheory Set Filter

namespace HotSpots.Cylinder

open WeightedSobolev

variable {n : ℕ} {A : ℝ} {B : Set (Space n)} (hA : 0 < A) (ho : IsOpen B)
  (hb : Bornology.IsBounded B) (hc : Convex ℝ B) (hn : B.Nonempty)
  (V : Weight (domain A B)) (W : Weight (slab (-A) A B))

theorem weightedEvenExtension_scalar_right (u : graph V) :
    scalarMap W (weightedEvenExtension hA ho hb hc hn V W u) =ᵐ[V.measure]
      scalarMap V u := by
  apply (scalar_fromBase_subset W V (slab_mono (a := 0) (b := A) (c := -A) (e := A) (neg_nonpos.mpr hA.le) le_rfl)
    (evenExtension hA ho hb hc hn (toBaseGraph V u))).trans
  apply (V.absolutelyContinuous.ae_eq (evenExtension_scalar_right hA ho hb hc hn (toBaseGraph V u))).trans
  exact scalar_toBaseGraph_ae V u

theorem weightedEvenExtension_scalar_left (L : Weight (slab (-A) 0 B)) (u : graph V) :
    scalarMap W (weightedEvenExtension hA ho hb hc hn V W u) =ᵐ[L.measure]
      (fun z => scalarMap V u (reflection n z)) := by
  apply (scalar_fromBase_subset W L (slab_mono (a := -A) (b := 0) (c := -A) (e := A) le_rfl hA.le)
    (evenExtension hA ho hb hc hn (toBaseGraph V u))).trans
  apply (L.absolutelyContinuous.ae_eq (evenExtension_scalar_left hA ho hb hc hn (toBaseGraph V u))).trans
  have h := (reflection_positive_preserving A B).quasiMeasurePreserving.ae_eq
    (V.toBase_ae (ℝ) (scalarMap V u))
  exact L.ae_iff.mpr h

theorem weightedEvenExtension_gradient_right (u : graph V) :
    gradientMap W (weightedEvenExtension hA ho hb hc hn V W u) =ᵐ[V.measure]
      gradientMap V u := by
  apply (gradient_fromBase_subset W V (slab_mono (a := 0) (b := A) (c := -A) (e := A) (neg_nonpos.mpr hA.le) le_rfl)
    (evenExtension hA ho hb hc hn (toBaseGraph V u))).trans
  apply (V.absolutelyContinuous.ae_eq (evenExtension_gradient_right hA ho hb hc hn (toBaseGraph V u))).trans
  exact gradient_toBaseGraph_ae V u

theorem weightedEvenExtension_gradient_left (L : Weight (slab (-A) 0 B)) (u : graph V) :
    gradientMap W (weightedEvenExtension hA ho hb hc hn V W u) =ᵐ[L.measure]
      (fun z => reflection n (gradientMap V u (reflection n z))) := by
  apply (gradient_fromBase_subset W L (slab_mono (a := -A) (b := 0) (c := -A) (e := A) le_rfl hA.le)
    (evenExtension hA ho hb hc hn (toBaseGraph V u))).trans
  apply (L.absolutelyContinuous.ae_eq (evenExtension_gradient_left hA ho hb hc hn (toBaseGraph V u))).trans
  have h := (reflection_positive_preserving A B).quasiMeasurePreserving.ae_eq
    (V.toBase_ae (Space (n + 1)) (gradientMap V u))
  have hR := h.fun_comp (reflection n)
  exact L.ae_iff.mpr hR

theorem weightedOddExtension_scalar_right (u : mixedSpace hA ho hb hc hn V) :
    scalarMap W (weightedOddExtension hA ho hb hc hn V W u) =ᵐ[V.measure]
      scalarMap V u.val := by
  apply (scalar_fromBase_subset W V (slab_mono (a := 0) (b := A) (c := -A) (e := A) (neg_nonpos.mpr hA.le) le_rfl)
    (oddExtension hA ho hb hc hn (mixedToBase hA ho hb hc hn V u))).trans
  apply (V.absolutelyContinuous.ae_eq (oddExtension_scalar_right hA ho hb hc hn (mixedToBase hA ho hb hc hn V u))).trans
  exact scalar_toBaseGraph_ae V u.val

theorem weightedOddExtension_scalar_left (L : Weight (slab (-A) 0 B)) (u : mixedSpace hA ho hb hc hn V) :
    scalarMap W (weightedOddExtension hA ho hb hc hn V W u) =ᵐ[L.measure]
      (fun z => -scalarMap V u.val (reflection n z)) := by
  apply (scalar_fromBase_subset W L (slab_mono (a := -A) (b := 0) (c := -A) (e := A) le_rfl hA.le)
    (oddExtension hA ho hb hc hn (mixedToBase hA ho hb hc hn V u))).trans
  apply (L.absolutelyContinuous.ae_eq (oddExtension_scalar_left hA ho hb hc hn (mixedToBase hA ho hb hc hn V u))).trans
  have h := (reflection_positive_preserving A B).quasiMeasurePreserving.ae_eq
    (V.toBase_ae (ℝ) (scalarMap V u.val))
  exact L.ae_iff.mpr (h.fun_comp Neg.neg)

theorem weightedOddExtension_gradient_right (u : mixedSpace hA ho hb hc hn V) :
    gradientMap W (weightedOddExtension hA ho hb hc hn V W u) =ᵐ[V.measure]
      gradientMap V u.val := by
  apply (gradient_fromBase_subset W V (slab_mono (a := 0) (b := A) (c := -A) (e := A) (neg_nonpos.mpr hA.le) le_rfl)
    (oddExtension hA ho hb hc hn (mixedToBase hA ho hb hc hn V u))).trans
  apply (V.absolutelyContinuous.ae_eq (oddExtension_gradient_right hA ho hb hc hn (mixedToBase hA ho hb hc hn V u))).trans
  exact gradient_toBaseGraph_ae V u.val

theorem weightedOddExtension_gradient_left (L : Weight (slab (-A) 0 B)) (u : mixedSpace hA ho hb hc hn V) :
    gradientMap W (weightedOddExtension hA ho hb hc hn V W u) =ᵐ[L.measure]
      (fun z => -reflection n (gradientMap V u.val (reflection n z))) := by
  apply (gradient_fromBase_subset W L (slab_mono (a := -A) (b := 0) (c := -A) (e := A) le_rfl hA.le)
    (oddExtension hA ho hb hc hn (mixedToBase hA ho hb hc hn V u))).trans
  apply (L.absolutelyContinuous.ae_eq (oddExtension_gradient_left hA ho hb hc hn (mixedToBase hA ho hb hc hn V u))).trans
  have h := (reflection_positive_preserving A B).quasiMeasurePreserving.ae_eq
    (V.toBase_ae (Space (n + 1)) (gradientMap V u.val))
  have hR := h.fun_comp (reflection n)
  exact L.ae_iff.mpr (hR.fun_comp Neg.neg)

end HotSpots.Cylinder
