import HotSpots.Regularity.Elliptic.FiniteBoxAtlas

/-! The full chart equations give both domain inclusions needed for full
H1 test transport, on the original PDE radius. -/
noncomputable section
set_option autoImplicit false
open Set

namespace HotSpots
variable {n : ℕ} {ι : Type*} {D : Set (Space (n + 1))}

theorem chartBox_mem_iff_full (b : Bool) {R : ℝ} (hR : 0 < R) (x : Space (n + 1)) :
    x ∈ chartBox n b R ↔ x ∈ Rectangles.fullBox (n + 1) R ∧
      if b then 0 < x (Fin.last n) else True := by
  cases b
  · simp only [chartBox, Bool.false_eq_true, ↓reduceIte, and_true]
  · constructor
    · intro hx
      exact ⟨chartBox_subset_full true hR hx, ((Rectangles.halfBox_mem n R x).mp hx).2.1⟩
    · rintro ⟨hx, hp⟩
      exact (Rectangles.halfBox_mem n R x).mpr ⟨fun i => hx i.castSucc, hp, (hx (Fin.last n)).2⟩

namespace FiniteBoxAtlas
variable (C : FiniteBoxAtlas ι n D)

theorem local_inside (i : ι) : chartBox n (C.boundary i) (C.radius i) ⊆ (C.coordinate i).homeomorph ⁻¹' D := by
  intro x hx
  obtain ⟨hbox, hside⟩ := (chartBox_mem_iff_full (C.boundary i) (C.radius_pos i) x).mp hx
  exact (C.equation i x hbox).mpr hside

theorem physical_inside (i : ι) : (C.coordinate i).homeomorph.symm ⁻¹' chartBox n (C.boundary i) (C.radius i) ⊆ D := by
  intro x hx
  have h := C.local_inside i hx
  simpa only [mem_preimage, Homeomorph.apply_symm_apply] using h

theorem physical_cover (i : ι) : D ∩ ((C.coordinate i).homeomorph.symm ⁻¹' Rectangles.fullBox (n + 1) (C.radius i)) ⊆
    (C.coordinate i).homeomorph.symm ⁻¹' chartBox n (C.boundary i) (C.radius i) := by
  intro x hx
  apply (chartBox_mem_iff_full (C.boundary i) (C.radius_pos i) _).mpr
  refine ⟨hx.2, (C.equation i _ hx.2).mp ?_⟩
  simpa only [Homeomorph.apply_symm_apply] using hx.1

end FiniteBoxAtlas
end HotSpots
