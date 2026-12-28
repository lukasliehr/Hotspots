import HotSpots.Sobolev.Cylinder.CylinderParityRestriction

/-! The half extensions are onto exactly the even and odd full graphs,
with restriction as the actual inverse and no extra regularity hypotheses. -/

noncomputable section
set_option autoImplicit false
open MeasureTheory Set Filter

namespace HotSpots.Cylinder

variable {n : ℕ} {A : ℝ} {B : Set (Space n)} (hA : 0 < A) (ho : IsOpen B)

include ho in
theorem graph_eq_of_half_restrictions (u v : Sobolev.graph (slab (-A) A B))
    (hl : restrictNegative hA u = restrictNegative hA v)
    (hr : restrictPositive hA u = restrictPositive hA v) : u = v := by
  apply Sobolev.scalarMap_injective (slab_open ho)
  apply Lp.ext
  apply slab_ae_of_halves (a := -A) (c := 0) (b := A) (neg_nonpos.mpr hA.le) hA.le
  · have h := restrictNegative_scalar hA u
    rw [hl] at h
    exact h.symm.trans (restrictNegative_scalar hA v)
  · have h := restrictPositive_scalar hA u
    rw [hr] at h
    exact h.symm.trans (restrictPositive_scalar hA v)

variable (hb : Bornology.IsBounded B) (hc : Convex ℝ B) (hn : B.Nonempty)

theorem evenExtension_restrict (u : Sobolev.graph (slab (-A) A B)) (hu : graphReflection A B u = u) :
    evenExtension hA ho hb hc hn (restrictPositive hA u) = u := by
  apply graph_eq_of_half_restrictions hA ho
  · exact (restrict_evenExtension_left hA ho hb hc hn (restrictPositive hA u)).trans
      (restrictNegative_of_even hA ho u hu).symm
  · exact restrict_evenExtension hA ho hb hc hn (restrictPositive hA u)

theorem oddExtension_restrict (u : Sobolev.graph (slab (-A) A B)) (hu : graphReflection A B u = -u) :
    oddExtension hA ho hb hc hn (restrictOdd hA ho hb hc hn u hu) = u := by
  apply graph_eq_of_half_restrictions hA ho
  · exact (restrict_oddExtension_left hA ho hb hc hn (restrictOdd hA ho hb hc hn u hu)).trans
      (restrictNegative_of_odd hA ho u hu).symm
  · exact restrict_oddExtension hA ho hb hc hn (restrictOdd hA ho hb hc hn u hu)

theorem exists_evenExtension_iff (u : Sobolev.graph (slab (-A) A B)) :
    (∃ v, evenExtension hA ho hb hc hn v = u) ↔ graphReflection A B u = u := by
  constructor
  · rintro ⟨v, rfl⟩
    exact evenExtension_reflection hA ho hb hc hn v
  · intro hu
    exact ⟨restrictPositive hA u, evenExtension_restrict hA ho hb hc hn u hu⟩

theorem exists_oddExtension_iff (u : Sobolev.graph (slab (-A) A B)) :
    (∃ v, oddExtension hA ho hb hc hn v = u) ↔ graphReflection A B u = -u := by
  constructor
  · rintro ⟨v, rfl⟩
    exact oddExtension_reflection hA ho hb hc hn v
  · intro hu
    exact ⟨restrictOdd hA ho hb hc hn u hu, oddExtension_restrict hA ho hb hc hn u hu⟩

end HotSpots.Cylinder
