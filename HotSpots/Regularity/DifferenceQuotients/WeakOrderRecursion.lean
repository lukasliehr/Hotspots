import HotSpots.Regularity.DifferenceQuotients.WeakWordOrder

/-! Finite weak order is equivalent to one derivative in each coordinate,
each of one lower order. This supports finite product and chain induction. -/
noncomputable section
set_option autoImplicit false
open MeasureTheory Set Filter

namespace HotSpots.WeakArray
variable {d m : ℕ} {D : Set (Space d)}

theorem hasOrder_zero (f : WeakPartial.Scalar D) : HasOrder D 0 f := by
  intro w hw
  have he : w = [] := List.length_eq_zero_iff.mp (Nat.eq_zero_of_le_zero hw)
  subst w
  exact ⟨f, rfl⟩

theorem hasOrder_add (ho : IsOpen D) {f g : WeakPartial.Scalar D}
    (hf : HasOrder D m f) (hg : HasOrder D m g) : HasOrder D m (f + g) := by
  obtain ⟨u, hu⟩ := (hasOrder_iff_array ho f).mp hf
  obtain ⟨z, hz⟩ := (hasOrder_iff_array ho g).mp hg
  exact (hasOrder_iff_array ho (f + g)).mpr ⟨u + z, by rw [map_add, hu, hz]⟩

theorem hasOrder_succ_iff (ho : IsOpen D) (f : WeakPartial.Scalar D) :
    HasOrder D (m + 1) f ↔ ∀ a : Fin d, ∃ g : WeakPartial.Scalar D,
      HasWeakPartial D (EuclideanSpace.single a 1) f g ∧ HasOrder D m g := by
  constructor
  · intro hf a
    obtain ⟨u, hu⟩ := (hasOrder_iff_array ho f).mp hf
    refine ⟨scalarMap D m (derivativeArray ho a u), ?_, hasOrder_scalar _⟩
    simpa only [hu] using derivativeArray_scalar_weak ho a u
  · intro hf w
    induction w using List.reverseRecOn with
    | nil =>
      intro _
      exact ⟨f, rfl⟩
    | append_singleton w a ih =>
      intro hw
      obtain ⟨g, hfg, hg⟩ := hf a
      obtain ⟨q, hq⟩ := hg w (by simp only [List.length_append, List.length_singleton] at hw; omega)
      refine ⟨q, (hasWord_append w [a]).mpr ⟨g, ?_, hq⟩⟩
      exact ⟨f, rfl, hfg⟩

end HotSpots.WeakArray
