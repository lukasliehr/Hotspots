import HotSpots.Regularity.DifferenceQuotients.WeakOrderRecursion
import HotSpots.Regularity.DifferenceQuotients.FirstWeakArray
import HotSpots.Regularity.Extension.WeakArrayRestriction

/-! Finite Sobolev order for literal representatives means existence of an
actual weak array with that scalar representative, with no regularity premise. -/
noncomputable section
set_option autoImplicit false
open MeasureTheory Set Filter

namespace HotSpots.WeakArray
variable {d m k : ℕ} {D U : Set (Space d)} {f g : Space d → ℝ}

def RawOrder (D : Set (Space d)) (m : ℕ) (f : Space d → ℝ) : Prop :=
  ∃ u : graph D m, scalarMap D m u =ᵐ[volume.restrict D] f

theorem RawOrder.memLp (h : RawOrder D m f) : MemLp f 2 (volume.restrict D) := by
  obtain ⟨u, hu⟩ := h
  exact (Lp.memLp _).ae_eq hu

theorem RawOrder.congr (h : RawOrder D m f) (he : f =ᵐ[volume.restrict D] g) : RawOrder D m g := by
  obtain ⟨u, hu⟩ := h
  exact ⟨u, hu.trans he⟩

theorem rawOrder_iff_hasOrder (ho : IsOpen D) (hf : MemLp f 2 (volume.restrict D)) :
    RawOrder D m f ↔ HasOrder D m (hf.toLp f) := by
  constructor
  · rintro ⟨u, hu⟩
    exact (hasOrder_iff_array ho _).mpr ⟨u, Lp.ext (hu.trans hf.coeFn_toLp.symm)⟩
  · intro h
    obtain ⟨u, hu⟩ := (hasOrder_iff_array ho _).mp h
    exact ⟨u, by rw [hu]; exact hf.coeFn_toLp⟩

theorem RawOrder.mono (h : RawOrder D m f) (hkm : k ≤ m) : RawOrder D k f := by
  obtain ⟨u, hu⟩ := h
  exact ⟨truncate hkm u, hu⟩

theorem RawOrder.restrict (h : RawOrder D m f) (hUD : U ⊆ D) : RawOrder U m f := by
  obtain ⟨u, hu⟩ := h
  exact ⟨WeakArray.restrict hUD u, (restrict_component_ae hUD u (root d m)).trans
    (ae_restrict_of_ae_restrict_of_subset hUD hu)⟩

theorem rawOrder_zero (ho : IsOpen D) (hf : MemLp f 2 (volume.restrict D)) : RawOrder D 0 f :=
  (rawOrder_iff_hasOrder ho hf).mpr (hasOrder_zero _)

theorem rawOrder_one_of_gradient {G : Space d → Space d} (hf : HasH1Gradient D f G) : RawOrder D 1 f := by
  obtain ⟨u, hu, _⟩ := exists_one_array (Sobolev.ofHasH1Gradient hf)
  exact ⟨u, by rw [hu]; exact Sobolev.scalar_ofHasH1Gradient hf⟩

theorem RawOrder.exists_gradient (h : RawOrder D 1 f) :
    ∃ G : Sobolev.VectorL2 D, HasH1Gradient D f G := by
  obtain ⟨u, hu⟩ := h
  exact ⟨oneGradient u.val, ((one_mem_graph_iff u.val).mp u.property).congr hu EventuallyEq.rfl⟩

theorem RawOrder.partial (ho : IsOpen D) (h : RawOrder D (m + 1) f) (a : Fin d)
    (hp : HasWeakPartial D (EuclideanSpace.single a 1) f g) : RawOrder D m g := by
  obtain ⟨u, hu⟩ := h
  exact ⟨derivativeArray ho a u,
    ((derivativeArray_scalar_weak ho a u).congr hu EventuallyEq.rfl).unique hp ho⟩

theorem rawOrder_succ_iff (ho : IsOpen D) : RawOrder D (m + 1) f ↔
    MemLp f 2 (volume.restrict D) ∧ ∀ a : Fin d, ∃ g : Space d → ℝ,
      HasWeakPartial D (EuclideanSpace.single a 1) f g ∧ RawOrder D m g := by
  constructor
  · intro h
    refine ⟨h.memLp, ?_⟩
    obtain ⟨u, hu⟩ := h
    intro a
    let V := derivativeArray (m := m) ho a u
    exact ⟨scalarMap D m V, (derivativeArray_scalar_weak ho a u).congr hu EventuallyEq.rfl,
      V, EventuallyEq.rfl⟩
  · rintro ⟨hf, h⟩
    apply (rawOrder_iff_hasOrder ho hf).mpr
    apply (hasOrder_succ_iff ho _).mpr
    intro a
    obtain ⟨g, hg, V, hV⟩ := h a
    exact ⟨scalarMap D m V, hg.congr hf.coeFn_toLp.symm hV.symm, hasOrder_scalar V⟩

end HotSpots.WeakArray
