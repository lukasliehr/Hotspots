import HotSpots.Foundations.CylinderDifferenceBounds
import HotSpots.Foundations.L2ExtendedDifference

/-! The sharp estimate for actual cylinder-domain classes, using zero extension
only to represent translations. The constant is the original axial L2 norm. -/
noncomputable section
set_option autoImplicit false
open MeasureTheory Set Filter
open scoped Topology

namespace HotSpots.Cylinder
variable {n : ℕ} {A : ℝ} {B : Set (Space n)}

theorem axialClass_extend {D : Set (Space (n + 1))} (hD : MeasurableSet D)
    (G : Lp (Space (n + 1)) 2 (volume.restrict D)) :
    axialClass volume (L2Restriction.extend hD rfl G) =
      L2Restriction.extend hD rfl (axialClass (volume.restrict D) G) := by
  have ha : ∀ᵐ x ∂volume, x ∈ D → axialClass (volume.restrict D) G x = axial n (G x) :=
    (ae_restrict_iff' hD).mp (axialClass_ae (volume.restrict D) G)
  apply Lp.ext
  filter_upwards [axialClass_ae volume (L2Restriction.extend hD rfl G),
    L2Restriction.extend_ae hD rfl G,
    L2Restriction.extend_ae hD rfl (axialClass (volume.restrict D) G), ha] with x hx hG hg ha
  rw [hx, hG, hg]
  by_cases hm : x ∈ D
  · simp only [indicator_of_mem hm, ha hm]
  · simp only [indicator_of_notMem hm, map_zero]

theorem window_subset {J : Set ℝ} (hJ : J ⊆ Ioo 0 A) : window J B ⊆ domain A B :=
  fun _ hx => ⟨hJ hx.1, hx.2⟩

theorem window_shift {J : Set ℝ} {h : ℝ}
    (hshift : MapsTo (fun x => x + h) J (Ioo 0 A)) :
    MapsTo (fun x => x + h • axis n) (window J B) (domain A B) := by
  intro z hz
  have he : coordinate n (z + h • axis n) = ((coordinate n z).1 + h, (coordinate n z).2) := by
    have hi := point_add_axis n (coordinate n z).1 h (coordinate n z).2
    simp only [Prod.eta, point_coordinate] at hi
    rw [hi, coordinate_point]
  change coordinate n (z + h • axis n) ∈ Ioo 0 A ×ˢ B
  rw [he]
  exact ⟨hshift hz.1, hz.2⟩

theorem domain_difference_norm_le (hA : 0 < A) (ho : IsOpen B) (hb : Bornology.IsBounded B)
    (hc : Convex ℝ B) (hn : B.Nonempty)
    (f : Lp ℝ 2 (volume.restrict (domain A B)))
    (G : Lp (Space (n + 1)) 2 (volume.restrict (domain A B)))
    (hf : HasH1Gradient (domain A B) f G)
    {J : Set ℝ} (hJ : MeasurableSet J) (hsub : J ⊆ Ioo 0 A)
    {h : ℝ} (hh : h ≠ 0) (hshift : MapsTo (fun x => x + h) J (Ioo 0 A)) :
    ‖L2Translation.domainDifference (window J B) (domain_open ho).measurableSet f (axis n) h‖ ≤
      ‖axialClass (volume.restrict (domain A B)) G‖ := by
  have hi := local_difference_norm_le hA ho hb hc hn
    (L2Restriction.extend (domain_open ho).measurableSet rfl f)
    (L2Restriction.extend (domain_open ho).measurableSet rfl G)
    (hf.zero_representatives (domain_open ho).measurableSet) hJ hsub hh hshift
  rwa [axialClass_extend, L2Restriction.extend_norm] at hi

theorem domain_difference_tendsto (hA : 0 < A) (ho : IsOpen B) (hb : Bornology.IsBounded B)
    (hc : Convex ℝ B) (hn : B.Nonempty)
    (f : Lp ℝ 2 (volume.restrict (domain A B)))
    (G : Lp (Space (n + 1)) 2 (volume.restrict (domain A B)))
    (hf : HasH1Gradient (domain A B) f G)
    {J : Set ℝ} (hJ : MeasurableSet J) (hsub : J ⊆ Ioo 0 A)
    (hshift : ∀ᶠ h : ℝ in 𝓝[≠] 0, MapsTo (fun x => x + h) J (Ioo 0 A)) :
    ∃ g : Lp ℝ 2 (volume.restrict (window J B)),
      g =ᵐ[volume.restrict (window J B)] (fun x => axial n (G x)) ∧
      Tendsto (L2Translation.domainDifference (window J B) (domain_open ho).measurableSet f (axis n))
        (𝓝[≠] 0) (𝓝 g) := by
  let g : Lp ℝ 2 (volume.restrict (window J B)) := L2Restriction.restrict rfl
    (L2Restriction.extend (domain_open ho).measurableSet rfl (axialClass (volume.restrict (domain A B)) G))
  refine ⟨g, ?_, ?_⟩
  · exact (L2Restriction.restrict_ae rfl _).trans
      (((L2Restriction.extend_ae_on (domain_open ho).measurableSet _).trans
        (axialClass_ae (volume.restrict (domain A B)) G)).filter_mono
          (ae_mono (Measure.restrict_mono_set volume (window_subset hsub))))
  · have ht := local_difference_tendsto hA ho hb hc hn
      (L2Restriction.extend (domain_open ho).measurableSet rfl f)
      (L2Restriction.extend (domain_open ho).measurableSet rfl G)
      (hf.zero_representatives (domain_open ho).measurableSet) hJ hsub hshift
    rwa [axialClass_extend] at ht

end HotSpots.Cylinder
