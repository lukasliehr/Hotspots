import HotSpots.Regularity.DifferenceQuotients.WeakPartialGraph
import HotSpots.Regularity.DifferenceQuotients.L2ExtendedDifference
import HotSpots.Heat.Approximation.L2RestrictionOperators

/-! Restricted translations of original domain L2 data converge strongly,
using scalar zero extension only as an ambient L2 function. -/
noncomputable section
set_option autoImplicit false
open MeasureTheory Set Filter
open scoped Topology

namespace HotSpots.L2Translation
variable {d : ℕ} {D S : Set (Space d)}

def domainShift (S : Set (Space d)) (hD : MeasurableSet D) (f : WeakPartial.Scalar D) (a : Space d) :
    WeakPartial.Scalar S :=
  L2Restriction.restrict rfl (translate (L2Restriction.extend hD rfl f) (-a))

theorem domainShift_ae (hD : MeasurableSet D) (hS : MeasurableSet S)
    (f : WeakPartial.Scalar D) (a : Space d) (ha : ∀ x ∈ S, x + a ∈ D) :
    domainShift S hD f a =ᵐ[volume.restrict S] (fun x => f (x + a)) := by
  have he := (measurePreserving_add_right volume a).quasiMeasurePreserving.ae_eq (L2Restriction.extend_ae hD rfl f)
  filter_upwards [L2Restriction.restrict_ae (S := S) rfl (translate (L2Restriction.extend hD rfl f) (-a)),
    ae_restrict_of_ae (translate_ae (L2Restriction.extend hD rfl f) (-a)), ae_restrict_of_ae he,
    ae_restrict_mem hS] with x hr ht heq hx
  change L2Restriction.restrict rfl (translate (L2Restriction.extend hD rfl f) (-a)) x = _
  rw [hr, ht, sub_neg_eq_add]
  change L2Restriction.extend hD rfl f (x + a) = _
  simp only [Function.comp_def] at heq
  rw [heq, indicator_of_mem (ha x hx)]

theorem domainShift_tendsto (hD : MeasurableSet D) (hS : MeasurableSet S) (hSD : S ⊆ D)
    (f : WeakPartial.Scalar D) :
    Tendsto (domainShift S hD f) (𝓝 0)
      (𝓝 (L2Restriction.restrict (Measure.restrict_restrict_of_subset hSD).symm f)) := by
  have hn : Tendsto (fun a : Space d => -a) (𝓝 0) (𝓝 0) := by
    simpa only [neg_zero] using continuous_neg.tendsto (0 : Space d)
  have ht := ((L2Restriction.restrictL (E := ℝ) hS rfl).continuous.tendsto
    (L2Restriction.extend hD rfl f)).comp
    ((translate_tendsto_zero (L2Restriction.extend hD rfl f)).comp hn)
  have he : L2Restriction.restrict (S := S) rfl (L2Restriction.extend hD rfl f) =
      L2Restriction.restrict (Measure.restrict_restrict_of_subset hSD).symm f := by
    apply Lp.ext
    filter_upwards [L2Restriction.restrict_ae (S := S) rfl (L2Restriction.extend hD rfl f),
      ae_restrict_of_ae_restrict_of_subset hSD (L2Restriction.extend_ae_on hD f),
      L2Restriction.restrict_ae (Measure.restrict_restrict_of_subset hSD).symm f] with x h1 h2 h3
    exact h1.trans (h2.trans h3.symm)
  simpa only [domainShift, Function.comp_def, L2Restriction.restrictL_apply, he] using! ht

end HotSpots.L2Translation
