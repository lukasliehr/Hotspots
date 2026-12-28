import HotSpots.Regularity.Extension.FiniteReflectionAmbient
import HotSpots.Regularity.Extension.WeakArrayRestrictionOperator
import HotSpots.Regularity.Extension.FiniteSmoothPairs

/-! Smooth density and closedness pass the explicit reflection to finite
Sobolev arrays. The operator retains every component on the positive slab. -/
noncomputable section
set_option autoImplicit false
open MeasureTheory Set Filter

namespace HotSpots.FiniteReflection
open Cylinder
variable {n m : ℕ} {a b : ℝ} {B : Set (Space n)}

theorem ambientL_mem_of_density (ha : a < 0) (hb : 0 < b) (ho : IsOpen B)
    (hB : Bornology.IsBounded B) (hc : Convex ℝ B) (hn : B.Nonempty)
    (hsample : ∀ j : Fin m, slab a 0 B ⊆ AxialScaling.linear n (node j) ⁻¹' slab 0 b B)
    (u : WeakArray.graph (slab 0 b B) m) (hu : u ∈ closure (WeakArray.smoothPairs (slab 0 b B) m)) :
    ambientL ha.le hb.le ho hsample u.val ∈ WeakArray.graph (slab a b B) m := by
  have hclosed : IsClosed {z : WeakArray.graph (slab 0 b B) m |
      ambientL ha.le hb.le ho hsample z.val ∈ WeakArray.graph (slab a b B) m} :=
    (WeakArray.graph_isClosed (slab a b B) m).preimage
      ((ambientL ha.le hb.le ho hsample).continuous.comp continuous_subtype_val)
  apply (closure_minimal ?_ hclosed) hu
  rintro z ⟨f, hf, hcompact, hz⟩
  let φ : SmoothWeakArray.Test (n + 1) := ⟨f, hf, hcompact, subset_univ _⟩
  have he : z = SmoothWeakArray.onArray (slab 0 b B) m φ :=
    SmoothWeakArray.eq_of_scalar_ae (slab_open ho) z φ hz
  rw [he]
  change ambientL ha.le hb.le ho hsample (SmoothWeakArray.ambient (slab 0 b B) m φ) ∈ WeakArray.graph (slab a b B) m
  rw [ambientL_smooth ha hb ho hB hc hn hsample]
  exact (smoothExtension ha hb ho hB hc hn φ).property

theorem ambientL_right_ae (ha : a ≤ 0) (hb : 0 ≤ b) (ho : IsOpen B)
    (hsample : ∀ j : Fin m, slab a 0 B ⊆ AxialScaling.linear n (node j) ⁻¹' slab 0 b B)
    (u : WeakArray.Ambient (slab 0 b B) m) (w : WeakArray.Word (n + 1) m) :
    ambientL ha hb ho hsample u w =ᵐ[volume.restrict (slab 0 b B)] u w :=
  l2join_right_ae ha hb ho _ _

variable {D : Set (Space (n + 1))}

def localExtension (ha : a < 0) (hb : 0 < b) (ho : IsOpen B)
    (hB : Bornology.IsBounded B) (hc : Convex ℝ B) (hn : B.Nonempty)
    (hsample : ∀ j : Fin m, slab a 0 B ⊆ AxialScaling.linear n (node j) ⁻¹' slab 0 b B)
    (hsub : slab 0 b B ⊆ D)
    (hdensity : ∀ u : WeakArray.graph D m,
      WeakArray.restrict hsub u ∈ closure (WeakArray.smoothPairs (slab 0 b B) m)) :
    WeakArray.graph D m →L[ℝ] WeakArray.graph (slab a b B) m :=
  ((ambientL ha.le hb.le ho hsample).comp ((WeakArray.graph (slab 0 b B) m).subtypeL.comp
    (WeakArray.restrictL hsub (slab_open ho).measurableSet))).codRestrict _
      (fun u => ambientL_mem_of_density ha hb ho hB hc hn hsample (WeakArray.restrict hsub u) (hdensity u))

theorem localExtension_component_right (ha : a < 0) (hb : 0 < b) (ho : IsOpen B)
    (hB : Bornology.IsBounded B) (hc : Convex ℝ B) (hn : B.Nonempty)
    (hsample : ∀ j : Fin m, slab a 0 B ⊆ AxialScaling.linear n (node j) ⁻¹' slab 0 b B)
    (hsub : slab 0 b B ⊆ D)
    (hdensity : ∀ u : WeakArray.graph D m,
      WeakArray.restrict hsub u ∈ closure (WeakArray.smoothPairs (slab 0 b B) m))
    (u : WeakArray.graph D m) (w : WeakArray.Word (n + 1) m) :
    (localExtension ha hb ho hB hc hn hsample hsub hdensity u).val w =ᵐ[volume.restrict (slab 0 b B)] u.val w :=
  (ambientL_right_ae ha.le hb.le ho hsample (WeakArray.restrict hsub u).val w).trans
    (WeakArray.restrict_component_ae hsub u w)

end HotSpots.FiniteReflection
