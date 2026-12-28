import HotSpots.Sobolev.Cylinder.SlabTrace
import HotSpots.Sobolev.Cylinder.SobolevRestriction

/-! The exact component trace bound and equality of traces obtained by
restricting one actual full graph to slabs with a common endpoint. -/

noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 800000
open MeasureTheory Set Filter

namespace HotSpots.Cylinder

theorem slab_point_mem_closure {n : ℕ} {a b : ℝ} {B : Set (Space n)} (hab : a < b)
    {s : ℝ} (hs : s ∈ Icc a b) {y : Space n} (hy : y ∈ closure B) :
    point n (s, y) ∈ closure (slab a b B) := by
  change point n (s, y) ∈ closure ((coordinate n).toHomeomorph ⁻¹' (Ioo a b ×ˢ B))
  rw [← (coordinate n).toHomeomorph.preimage_closure (Ioo a b ×ˢ B)]
  change coordinate n (point n (s, y)) ∈ closure (Ioo a b ×ˢ B)
  rw [coordinate_point, closure_prod_eq, closure_Ioo hab.ne]
  exact ⟨hs, hy⟩

theorem slabTrace_component_bound {n : ℕ} {a b : ℝ} {B : Set (Space n)}
    (hab : a < b) (ho : IsOpen B) (hb : Bornology.IsBounded B) (hc : Convex ℝ B)
    (hn : B.Nonempty) (right : Bool) (u : Sobolev.graph (slab a b B)) :
    (∫ y in B, (slabTrace hab ho hb hc hn right u y) ^ 2) ≤
      (2 / (b - a)) * (∫ z in slab a b B, Sobolev.scalarMap _ u z ^ 2) +
      (2 * (b - a)) * ∫ z in slab a b B, axial n (Sobolev.gradientMap _ u z) ^ 2 := by
  let U := toCanonical a b B u
  have hs : (∫ z in domain (b - a) B, ‖Sobolev.scalarMap _ U z‖ ^ 2) =
      ∫ z in slab a b B, Sobolev.scalarMap _ u z ^ 2 := by
    calc
      _ = ∫ z in domain (b - a) B, Sobolev.scalarMap _ u (z + shiftVector n a) ^ 2 := by
        apply integral_congr_ae
        filter_upwards [toCanonical_scalar a b B u] with z hz
        rw [hz, Real.norm_eq_abs, sq_abs]
      _ = _ := by
        rw [← translation_slab a b B]
        exact Translation.integral (shiftVector n a) (slab a b B)
          (fun z => Sobolev.scalarMap (slab a b B) u z ^ 2)
  have hg : (∫ z in domain (b - a) B, ‖axial n (Sobolev.gradientMap _ U z)‖ ^ 2) =
      ∫ z in slab a b B, axial n (Sobolev.gradientMap _ u z) ^ 2 := by
    calc
      _ = ∫ z in domain (b - a) B, axial n (Sobolev.gradientMap _ u (z + shiftVector n a)) ^ 2 := by
        apply integral_congr_ae
        filter_upwards [toCanonical_gradient a b B u] with z hz
        rw [hz, Real.norm_eq_abs, sq_abs]
      _ = _ := by
        rw [← translation_slab a b B]
        exact Translation.integral (shiftVector n a) (slab a b B)
          (fun z => axial n (Sobolev.gradientMap (slab a b B) u z) ^ 2)
  have h := traceL2_norm_sq_le (sub_pos.mpr hab) ho hb hc hn right U
  rw [hs, hg] at h
  change ‖slabTrace hab ho hb hc hn right u‖ ^ 2 ≤ _ at h
  simpa only [BoundedWeight.l2_norm_sq_integral, Real.norm_eq_abs, sq_abs] using h

theorem slab_restriction_trace_eq {n : ℕ} {a b c d e f : ℝ} {B : Set (Space n)}
    (hab : a < b) (hcd : c < d) (hef : e < f)
    (ho : IsOpen B) (hb : Bornology.IsBounded B) (hc : Convex ℝ B) (hn : B.Nonempty)
    (hsub1 : slab c d B ⊆ slab a b B) (hsub2 : slab e f B ⊆ slab a b B)
    (right1 right2 : Bool) (he : slabEndpoint c d right1 = slabEndpoint e f right2)
    (u : Sobolev.graph (slab a b B)) :
    slabTrace hcd ho hb hc hn right1 (Sobolev.restrict hsub1 u) =
      slabTrace hef ho hb hc hn right2 (Sobolev.restrict hsub2 u) := by
  let T1 := (slabTrace hcd ho hb hc hn right1).comp (Sobolev.restrict hsub1)
  let T2 := (slabTrace hef ho hb hc hn right2).comp (Sobolev.restrict hsub2)
  have hsmooth : EqOn T1 T2 (Sobolev.smoothPairs (slab a b B)) := by
    rintro v ⟨g, hg, hgs, hcompact, rfl⟩
    have hrep1 : Sobolev.scalarMap _ (Sobolev.restrict hsub1 (Sobolev.ofHasH1Gradient hg))
        =ᵐ[volume.restrict (slab c d B)] g :=
      (Sobolev.restrict_scalar hsub1 _).trans
        (ae_restrict_of_ae_restrict_of_subset hsub1 (Sobolev.scalar_ofHasH1Gradient hg))
    have hrep2 : Sobolev.scalarMap _ (Sobolev.restrict hsub2 (Sobolev.ofHasH1Gradient hg))
        =ᵐ[volume.restrict (slab e f B)] g :=
      (Sobolev.restrict_scalar hsub2 _).trans
        (ae_restrict_of_ae_restrict_of_subset hsub2 (Sobolev.scalar_ofHasH1Gradient hg))
    apply Lp.ext
    have h1 := slabTrace_of_continuous_rep hcd ho hb hc hn right1 _ hgs.continuous.continuousOn hrep1
    have h2 := slabTrace_of_continuous_rep hef ho hb hc hn right2 _ hgs.continuous.continuousOn hrep2
    rw [he] at h1
    exact h1.trans h2.symm
  have hclosed := hsmooth.of_subset_closure T1.continuous.continuousOn T2.continuous.continuousOn
    subset_closure (Subset.refl _)
  have hmem := Sobolev.ofHasH1Gradient_mem_closure_smoothPairs (slab_open ho) (slab_bounded hb)
    (slab_convex hc) (slab_nonempty hab hn) (Sobolev.hasH1Gradient u)
  have hu : Sobolev.ofHasH1Gradient (Sobolev.hasH1Gradient u) = u :=
    Sobolev.scalarMap_injective (slab_open ho) (Lp.ext (Sobolev.scalar_ofHasH1Gradient (Sobolev.hasH1Gradient u)))
  rw [hu] at hmem
  exact hclosed hmem

end HotSpots.Cylinder
