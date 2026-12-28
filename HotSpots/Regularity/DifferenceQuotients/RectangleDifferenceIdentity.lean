import HotSpots.Regularity.DifferenceQuotients.RectangleWeakChart

/-! AC line identities in any chosen coordinate of an actual rectangle. -/
noncomputable section
set_option autoImplicit false
open MeasureTheory Set Filter

namespace HotSpots.Rectangles
variable {n : ℕ} {lo hi : Fin (n + 1) → ℝ}

def coordinateWindow (a : Fin (n + 1)) (lo hi : Fin (n + 1) → ℝ) (J : Set ℝ) :
    Set (Space (n + 1)) :=
  (chart a lo).symm ⁻¹' Cylinder.window J (box (transverseLower a lo) (transverseUpper a hi))

theorem coordinate_difference_identity (hbox : ∀ i, lo i < hi i)
    {f : Space (n + 1) → ℝ} {G : Space (n + 1) → Space (n + 1)}
    (hf : HasH1Gradient (box lo hi) f G) (hmf : StronglyMeasurable f) (hmG : StronglyMeasurable G)
    (a : Fin (n + 1)) {J : Set ℝ} (hJ : MeasurableSet J) (hsub : J ⊆ Ioo 0 (hi a - lo a))
    {h : ℝ} (hh : h ≠ 0) (hshift : MapsTo (fun x => x + h) J (Ioo 0 (hi a - lo a))) :
    (fun x => (f (x + h • EuclideanSpace.single a 1) - f x) / h) =ᵐ[volume.restrict (coordinateWindow a lo hi J)]
      (fun x => ∫ θ in (0 : ℝ)..1, inner ℝ (G (x + (θ * h) • EuclideanSpace.single a 1))
        (EuclideanSpace.single a 1)) := by
  have hB : ∀ i : Fin n, transverseLower a lo i < transverseUpper a hi i :=
    fun i => hbox (Equiv.swap 0 a i.succ)
  have he := Cylinder.ac_difference_identity (sub_pos.mpr (hbox a))
    (box_open _ _) (box_bounded _ _) (box_convex _ _) (box_nonempty hB)
    (chart_weak hf a) (hmf.comp_measurable (chart a lo).continuous.measurable)
    ((coordinateSwap a).symm.continuous.comp_stronglyMeasurable
      (hmG.comp_measurable (chart a lo).continuous.measurable)) hJ hsub hh hshift
  have ht := (chart_symm_restrict a lo _).quasiMeasurePreserving.ae_eq he
  filter_upwards [ht] with x hx
  simpa only [Function.comp_def, chart_add_axis, Homeomorph.apply_symm_apply,
    chart_axial_gradient] using hx

theorem box_subset {lo' hi' : Fin (n + 1) → ℝ}
    (hl : ∀ i, lo i ≤ lo' i) (hu : ∀ i, hi' i ≤ hi i) : box lo' hi' ⊆ box lo hi :=
  fun _ hx i => ⟨(hl i).trans_lt (hx i).1, (hx i).2.trans_le (hu i)⟩

theorem box_subset_coordinateWindow (a : Fin (n + 1)) {lo' hi' : Fin (n + 1) → ℝ}
    (hl : ∀ i, lo i ≤ lo' i) (hu : ∀ i, hi' i ≤ hi i) :
    box lo' hi' ⊆ coordinateWindow a lo hi (Ioo (lo' a - lo a) (hi' a - lo a)) := by
  intro x hx
  have hb : x ∈ box lo hi := box_subset hl hu hx
  have hc : (chart a lo).symm x ∈ Cylinder.domain (hi a - lo a)
      (box (transverseLower a lo) (transverseUpper a hi)) := by
    rw [← chart_box]
    simpa only [mem_preimage, Homeomorph.apply_symm_apply] using hb
  refine ⟨?_, hc.2⟩
  change (chart a lo).symm x 0 ∈ Ioo (lo' a - lo a) (hi' a - lo a)
  rw [chart_inverse_axis]
  exact ⟨sub_lt_sub_right (hx a).1 _, sub_lt_sub_right (hx a).2 _⟩

theorem box_difference_identity (hbox : ∀ i, lo i < hi i)
    {f : Space (n + 1) → ℝ} {G : Space (n + 1) → Space (n + 1)}
    (hf : HasH1Gradient (box lo hi) f G) (hmf : StronglyMeasurable f) (hmG : StronglyMeasurable G)
    (a : Fin (n + 1)) {lo' hi' : Fin (n + 1) → ℝ}
    (hl : ∀ i, lo i ≤ lo' i) (hu : ∀ i, hi' i ≤ hi i)
    {h : ℝ} (hh : h ≠ 0) (hlh : lo a + |h| ≤ lo' a) (huh : hi' a + |h| ≤ hi a) :
    (fun x => (f (x + h • EuclideanSpace.single a 1) - f x) / h) =ᵐ[volume.restrict (box lo' hi')]
      (fun x => ∫ θ in (0 : ℝ)..1, inner ℝ (G (x + (θ * h) • EuclideanSpace.single a 1))
        (EuclideanSpace.single a 1)) := by
  apply (coordinate_difference_identity hbox hf hmf hmG a measurableSet_Ioo ?_ hh ?_).filter_mono
    (ae_mono (Measure.restrict_mono_set volume (box_subset_coordinateWindow a hl hu)))
  · intro x hx
    exact ⟨by linarith [hx.1, hl a], by linarith [hx.2, hu a]⟩
  · intro x hx
    exact ⟨by linarith [hx.1, neg_abs_le h], by linarith [hx.2, le_abs_self h]⟩

end HotSpots.Rectangles
