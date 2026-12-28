import HotSpots.Regularity.DifferenceQuotients.RectangleDifferenceIdentity
import HotSpots.Regularity.DifferenceQuotients.L2CoordinateExtension
import HotSpots.Regularity.DifferenceQuotients.L2ExtendedDifference

/-! Sharp local L2 coordinate difference estimates on actual rectangular weak
pairs. Only the chosen coordinate needs a margin for convergence. -/
noncomputable section
set_option autoImplicit false
open MeasureTheory Set Filter
open scoped Topology

namespace HotSpots.Rectangles
variable {n : ℕ} {lo hi lo' hi' : Fin (n + 1) → ℝ}

abbrev coordinateClass (D : Set (Space (n + 1))) (a : Fin (n + 1))
    (G : Lp (Space (n + 1)) 2 (volume.restrict D)) : Lp ℝ 2 (volume.restrict D) :=
  L2Coordinates.coordinate (volume.restrict D) (EuclideanSpace.basisFun (Fin (n + 1)) ℝ) a G

theorem extended_coordinate_ae {D : Set (Space (n + 1))} (hD : MeasurableSet D)
    (a : Fin (n + 1)) (G : Lp (Space (n + 1)) 2 (volume.restrict D)) :
    L2Restriction.extend hD rfl (coordinateClass D a G) =ᵐ[volume]
      (fun x => inner ℝ (L2Restriction.extend hD rfl G x) (EuclideanSpace.single a 1)) := by
  rw [coordinateClass, ← L2Coordinates.coordinate_extend]
  simpa only [EuclideanSpace.basisFun_apply, real_inner_comm] using
    L2Coordinates.coordinate_ae volume (EuclideanSpace.basisFun (Fin (n + 1)) ℝ) a
      (L2Restriction.extend hD rfl G)

theorem domain_box_difference_identity (hbox : ∀ i, lo i < hi i)
    (f : Lp ℝ 2 (volume.restrict (box lo hi)))
    (G : Lp (Space (n + 1)) 2 (volume.restrict (box lo hi)))
    (hf : HasH1Gradient (box lo hi) f G) (a : Fin (n + 1))
    (hl : ∀ i, lo i ≤ lo' i) (hu : ∀ i, hi' i ≤ hi i)
    {h : ℝ} (hh : h ≠ 0) (hlh : lo a + |h| ≤ lo' a) (huh : hi' a + |h| ≤ hi a) :
    (fun x => (L2Restriction.extend (box_open lo hi).measurableSet rfl f (x + h • EuclideanSpace.single a 1) -
      L2Restriction.extend (box_open lo hi).measurableSet rfl f x) / h) =ᵐ[volume.restrict (box lo' hi')]
      (fun x => ∫ θ in (0 : ℝ)..1,
        L2Restriction.extend (box_open lo hi).measurableSet rfl (coordinateClass (box lo hi) a G)
          (x + (θ * h) • EuclideanSpace.single a 1)) := by
  have he := box_difference_identity hbox (hf.zero_representatives (box_open lo hi).measurableSet)
    (Lp.stronglyMeasurable _) (Lp.stronglyMeasurable _) a hl hu hh hlh huh
  exact he.trans ((L2Translation.line_integral_congr
    (extended_coordinate_ae (box_open lo hi).measurableSet a G) (EuclideanSpace.single a 1) h).symm.filter_mono
      (ae_mono Measure.restrict_le_self))

theorem box_difference_norm_le (hbox : ∀ i, lo i < hi i)
    (f : Lp ℝ 2 (volume.restrict (box lo hi)))
    (G : Lp (Space (n + 1)) 2 (volume.restrict (box lo hi)))
    (hf : HasH1Gradient (box lo hi) f G) (a : Fin (n + 1))
    (hl : ∀ i, lo i ≤ lo' i) (hu : ∀ i, hi' i ≤ hi i)
    {h : ℝ} (hh : h ≠ 0) (hlh : lo a + |h| ≤ lo' a) (huh : hi' a + |h| ≤ hi a) :
    ‖L2Translation.domainDifference (box lo' hi') (box_open lo hi).measurableSet f
      (EuclideanSpace.single a 1) h‖ ≤ ‖coordinateClass (box lo hi) a G‖ := by
  have hb := L2Translation.localDifference_norm_le _ _ _ _ h
    (domain_box_difference_identity hbox f G hf a hl hu hh hlh huh)
  rwa [L2Restriction.extend_norm] at hb

theorem box_difference_tendsto (hbox : ∀ i, lo i < hi i)
    (f : Lp ℝ 2 (volume.restrict (box lo hi)))
    (G : Lp (Space (n + 1)) 2 (volume.restrict (box lo hi)))
    (hf : HasH1Gradient (box lo hi) f G) (a : Fin (n + 1))
    (hl : ∀ i, lo i ≤ lo' i) (hu : ∀ i, hi' i ≤ hi i)
    (hla : lo a < lo' a) (hua : hi' a < hi a) :
    ∃ g : Lp ℝ 2 (volume.restrict (box lo' hi')),
      g =ᵐ[volume.restrict (box lo' hi')] (fun x => inner ℝ (G x) (EuclideanSpace.single a 1)) ∧
      Tendsto (L2Translation.domainDifference (box lo' hi') (box_open lo hi).measurableSet f
        (EuclideanSpace.single a 1)) (𝓝[≠] 0) (𝓝 g) := by
  let g : Lp ℝ 2 (volume.restrict (box lo' hi')) := L2Restriction.restrict rfl
    (L2Restriction.extend (box_open lo hi).measurableSet rfl (coordinateClass (box lo hi) a G))
  refine ⟨g, ?_, ?_⟩
  · have hcoord : coordinateClass (box lo hi) a G =ᵐ[volume.restrict (box lo hi)]
        (fun x => inner ℝ (G x) (EuclideanSpace.single a 1)) := by
      simpa only [EuclideanSpace.basisFun_apply, real_inner_comm] using
        L2Coordinates.coordinate_ae _ (EuclideanSpace.basisFun (Fin (n + 1)) ℝ) a G
    exact (L2Restriction.restrict_ae (S := box lo' hi') rfl _).trans
      (((L2Restriction.extend_ae_on (box_open lo hi).measurableSet _).trans hcoord).filter_mono
        (ae_mono (Measure.restrict_mono_set volume (box_subset hl hu))))
  · apply L2Translation.localDifference_tendsto _ (box_open lo' hi').measurableSet
    have ht : Tendsto (fun h : ℝ => |h|) (𝓝[≠] 0) (𝓝 0) := by
      simpa only [abs_zero] using (continuous_abs.tendsto (0 : ℝ)).mono_left nhdsWithin_le_nhds
    filter_upwards [ht.eventually (gt_mem_nhds (sub_pos.mpr hla)),
      ht.eventually (gt_mem_nhds (sub_pos.mpr hua)), self_mem_nhdsWithin] with h h₁ h₂ hh
    exact domain_box_difference_identity hbox f G hf a hl hu hh (by linarith) (by linarith)

end HotSpots.Rectangles
