import HotSpots.Regularity.DifferenceQuotients.L2LocalDifference
import HotSpots.Sobolev.Cylinder.WeakTranslation

/-! Difference quotients of domain classes via scalar zero extension. Only the
values inside the domain are used; no derivative across its boundary is asserted. -/
noncomputable section
set_option autoImplicit false
open MeasureTheory Set Filter

namespace HotSpots.L2Restriction
variable {d : ℕ} {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  {D : Set (Space d)}

theorem extend_ae_on (hD : MeasurableSet D) (f : Lp E 2 (volume.restrict D)) :
    extend hD rfl f =ᵐ[volume.restrict D] f := by
  have he := restrict_ae (S := D) rfl (extend hD rfl f)
  rw [restrict_extend hD rfl f] at he
  exact he.symm

end HotSpots.L2Restriction

namespace HotSpots.L2Translation
variable {d : ℕ} {D : Set (Space d)}

def domainDifference (S : Set (Space d)) (hD : MeasurableSet D)
    (f : Lp ℝ 2 (volume.restrict D)) (v : Space d) (h : ℝ) : Lp ℝ 2 (volume.restrict S) :=
  localDifference S (L2Restriction.extend hD rfl f) v h

theorem domainDifference_ae (S : Set (Space d)) (hD : MeasurableSet D)
    (f : Lp ℝ 2 (volume.restrict D)) (v : Space d) (h : ℝ)
    (hsub : S ⊆ D) (hshift : MapsTo (fun x => x + h • v) S D) :
    domainDifference S hD f v h =ᵐ[volume.restrict S]
      (fun x => (f (x + h • v) - f x) / h) := by
  have hf := L2Restriction.extend_ae_on hD f
  have ht := Translation.congr_ae (h • v) hf
  have hs := ht.filter_mono (ae_mono (Measure.restrict_mono_set volume hshift))
  filter_upwards [localDifference_ae S (L2Restriction.extend hD rfl f) v h,
    hf.filter_mono (ae_mono (Measure.restrict_mono_set volume hsub)), hs] with x hx hf ht
  change localDifference S (L2Restriction.extend hD rfl f) v h x = _
  rw [hx, hf, ht]

end HotSpots.L2Translation

namespace HotSpots.HasH1Gradient
variable {d : ℕ} {D : Set (Space d)}

theorem zero_representatives (hD : MeasurableSet D)
    {f : Lp ℝ 2 (volume.restrict D)} {G : Lp (Space d) 2 (volume.restrict D)}
    (hf : HasH1Gradient D f G) :
    HasH1Gradient D (L2Restriction.extend hD rfl f) (L2Restriction.extend hD rfl G) :=
  hf.congr (L2Restriction.extend_ae_on hD f).symm (L2Restriction.extend_ae_on hD G).symm

end HotSpots.HasH1Gradient
