import HotSpots.Sobolev.Cylinder.HalfReflectionTrace
import HotSpots.Sobolev.Cylinder.SlabL2Gluing

/-! Reflection identities assembled from actual representatives on the
two halves, transporting each exceptional set by the proved reflection. -/

noncomputable section
set_option autoImplicit false
open MeasureTheory Set Filter

namespace HotSpots.Cylinder

variable {n : ℕ}

theorem reflection_negative_preserving (A : ℝ) (B : Set (Space n)) :
    MeasurePreserving (reflection n) (volume.restrict (domain A B)) (volume.restrict (slab (-A) 0 B)) := by
  change MeasurePreserving (reflection n) (volume.restrict (slab 0 A B)) (volume.restrict (slab (-A) 0 B))
  simpa only [reflection_slab, neg_neg, neg_zero] using
    Orthogonal.preserving (reflection n) (slab (-A) 0 B)

theorem reflection_of_half_representatives {E : Type*} {A : ℝ} {B : Set (Space n)} (hA : 0 < A)
    (R : E → E) (hR : ∀ z, R (R z) = z) {f g : Space (n + 1) → E}
    (hl : f =ᵐ[volume.restrict (slab (-A) 0 B)] (fun z => R (g (reflection n z))))
    (hr : f =ᵐ[volume.restrict (domain A B)] g) :
    (fun z => f (reflection n z)) =ᵐ[volume.restrict (slab (-A) A B)] (fun z => R (f z)) := by
  apply slab_ae_of_halves (a := -A) (c := 0) (b := A) (by linarith) hA.le
  · filter_upwards [hl, (reflection_positive_preserving A B).quasiMeasurePreserving.ae_eq hr] with z hz hs
    simp only [Function.comp_apply] at hs
    rw [hs, hz, hR]
  · filter_upwards [hr, (reflection_negative_preserving A B).quasiMeasurePreserving.ae_eq hl] with z hz hs
    simp only [Function.comp_apply] at hs
    rw [hs, reflection_involutive, hz]

end HotSpots.Cylinder
