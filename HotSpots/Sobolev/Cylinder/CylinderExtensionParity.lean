import HotSpots.Sobolev.Cylinder.CylinderExtensionRepresentatives
import HotSpots.Sobolev.Cylinder.SymmetricHalfRepresentatives
import HotSpots.Sobolev.Cylinder.CylinderGraphReflection

/-! The constructed half extensions have their stated parity on the
actual full graph, with no representative-level pointwise assumptions. -/

noncomputable section
set_option autoImplicit false
open MeasureTheory Set Filter

namespace HotSpots.Cylinder

variable {n : ℕ} {A : ℝ} {B : Set (Space n)} (hA : 0 < A) (ho : IsOpen B)
  (hb : Bornology.IsBounded B) (hc : Convex ℝ B) (hn : B.Nonempty)

theorem evenExtension_reflection (u : Sobolev.graph (domain A B)) :
    graphReflection A B (evenExtension hA ho hb hc hn u) = evenExtension hA ho hb hc hn u := by
  apply Sobolev.scalarMap_injective (slab_open ho)
  apply Lp.ext
  apply (graphReflection_scalar A B (evenExtension hA ho hb hc hn u)).trans
  exact reflection_of_half_representatives hA id (fun _ => rfl)
    (evenExtension_scalar_left hA ho hb hc hn u) (evenExtension_scalar_right hA ho hb hc hn u)

theorem oddExtension_reflection (u : halfZeroTrace hA ho hb hc hn) :
    graphReflection A B (oddExtension hA ho hb hc hn u) = - oddExtension hA ho hb hc hn u := by
  apply Sobolev.scalarMap_injective (slab_open ho)
  apply Lp.ext
  apply (graphReflection_scalar A B (oddExtension hA ho hb hc hn u)).trans
  apply EventuallyEq.trans _ (Sobolev.scalar_neg_ae (oddExtension hA ho hb hc hn u)).symm
  exact reflection_of_half_representatives hA Neg.neg (fun _ => neg_neg _)
    (oddExtension_scalar_left hA ho hb hc hn u) (oddExtension_scalar_right hA ho hb hc hn u)

theorem evenExtension_injective : Function.Injective (evenExtension hA ho hb hc hn) := by
  intro u v he
  have h := congrArg (Sobolev.restrict
    (slab_mono (a := 0) (b := A) (c := -A) (e := A) (by linarith) le_rfl)) he
  simp only [restrict_evenExtension hA ho hb hc hn] at h
  exact h

theorem oddExtension_injective : Function.Injective (oddExtension hA ho hb hc hn) := by
  intro u v he
  apply Subtype.ext
  have h := congrArg (Sobolev.restrict
    (slab_mono (a := 0) (b := A) (c := -A) (e := A) (by linarith) le_rfl)) he
  simp only [restrict_oddExtension hA ho hb hc hn] at h
  exact h

end HotSpots.Cylinder
