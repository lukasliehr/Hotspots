import HotSpots.Barrel.Geometry.BarrelClosure

/-! The barrel in the original Euclidean space, with its entire closure and frontier. -/

noncomputable section
set_option autoImplicit false
open Set Metric

namespace HotSpots.Barrel

abbrev coordinates (k p : ℕ) : Space (k + p) ≃L[ℝ] Space k × Space p :=
  EuclideanSpace.finAddEquivProd

def domain {k : ℕ} (p : ℕ) (D : Set (Space k)) (R : Space k → ℝ) : Set (Space (k + p)) :=
  coordinates k p ⁻¹' openBarrel D R

variable {k : ℕ} (p : ℕ) {D : Set (Space k)} {R : Space k → ℝ}

theorem domain_nonempty (hn : D.Nonempty) (hpos : ∀ x ∈ closure D, 0 < R x) :
    (domain p D R).Nonempty := by
  obtain ⟨z, hz⟩ := openBarrel_nonempty (F := Space p) hn hpos
  refine ⟨(coordinates k p).symm z, ?_⟩
  simpa only [domain, mem_preimage, ContinuousLinearEquiv.apply_symm_apply] using hz

theorem domain_open (ho : IsOpen D) (hR : ContinuousOn R (closure D)) : IsOpen (domain p D R) :=
  (openBarrel_isOpen ho hR).preimage (coordinates k p).continuous

theorem domain_convex (hc : Convex ℝ D) (hR : ConcaveOn ℝ (closure D) R) :
    Convex ℝ (domain p D R) :=
  (openBarrel_convex hc hR).linear_preimage (coordinates k p).toLinearMap

theorem domain_bounded (hb : Bornology.IsBounded D) (hR : ContinuousOn R (closure D)) :
    Bornology.IsBounded (domain p D R) := by
  have he : domain p D R = (coordinates k p).symm '' openBarrel D R := by
    ext z
    constructor
    · intro hz
      exact ⟨coordinates k p z, hz, (coordinates k p).symm_apply_apply z⟩
    · rintro ⟨z, hz, rfl⟩
      simpa only [domain, mem_preimage, ContinuousLinearEquiv.apply_symm_apply] using hz
  rw [he]
  exact (coordinates k p).symm.lipschitz.isBounded_image (openBarrel_bounded hb hR)

theorem domain_closure (hR : ContinuousOn R (closure D)) (hpos : ∀ x ∈ closure D, 0 < R x) :
    closure (domain p D R) =
      {z | (coordinates k p z).1 ∈ closure D ∧ ‖(coordinates k p z).2‖ ≤ R (coordinates k p z).1} := by
  change closure ((coordinates k p).toHomeomorph ⁻¹' openBarrel D R) = _
  rw [← Homeomorph.preimage_closure, openBarrel_closure hR hpos]
  rfl

theorem domain_frontier (ho : IsOpen D) (hR : ContinuousOn R (closure D))
    (hpos : ∀ x ∈ closure D, 0 < R x) :
    frontier (domain p D R) =
      {z | (coordinates k p z).1 ∈ closure D ∧ ‖(coordinates k p z).2‖ = R (coordinates k p z).1} ∪
      {z | (coordinates k p z).1 ∈ frontier D ∧ ‖(coordinates k p z).2‖ ≤ R (coordinates k p z).1} := by
  change frontier ((coordinates k p).toHomeomorph ⁻¹' openBarrel D R) = _
  rw [← Homeomorph.preimage_frontier, openBarrel_frontier ho hR hpos]
  rfl

theorem domain_isBoundedConvexDomain (hD : IsBoundedConvexDomain D)
    (hR : ContinuousOn R (closure D)) (hconc : ConcaveOn ℝ (closure D) R)
    (hpos : ∀ x ∈ closure D, 0 < R x) : IsBoundedConvexDomain (domain p D R) :=
  ⟨domain_nonempty p hD.1 hpos, domain_open p hD.2.1 hR,
    domain_bounded p hD.2.2.1 hR, domain_convex p hD.2.2.2 hconc⟩

end HotSpots.Barrel
