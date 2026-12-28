import HotSpots.Regularity.Extension.WeakArrayTranslation
import HotSpots.Regularity.Extension.WeakArrayConvergence
import HotSpots.Regularity.Extension.L2DomainShift

/-! Translated finite arrays converge on a fixed smaller set whenever every
translated sample lies in the original domain. This includes normal shifts. -/
noncomputable section
set_option autoImplicit false
open MeasureTheory Set Filter
open scoped Topology

namespace HotSpots.WeakArrayTranslation
variable {d m : ℕ} {D S : Set (Space d)}

theorem restricted_tendsto (hD : MeasurableSet D) (hS : MeasurableSet S) (hSD : S ⊆ D)
    {a : ℕ → Space d} (ha : Tendsto a atTop (𝓝 0)) (hshift : ∀ j, S ⊆ Translation.domain (a j) D)
    (u : WeakArray.graph D m) :
    Tendsto (fun j => WeakArray.restrict (hshift j) (onArray (a j) u)) atTop
      (𝓝 (WeakArray.restrict hSD u)) := by
  apply WeakArray.tendsto_of_components
  intro w
  have he (j : ℕ) : (WeakArray.restrict (hshift j) (onArray (a j) u)).val w =
      L2Translation.domainShift S hD (u.val w) (a j) := by
    apply Lp.ext
    exact (restricted_component_ae (a j) (hshift j) u w).trans
      (L2Translation.domainShift_ae hD hS (u.val w) (a j) (hshift j)).symm
  change Tendsto (fun j => (WeakArray.restrict (hshift j) (onArray (a j) u)).val w) atTop
    (𝓝 (L2Restriction.restrict (Measure.restrict_restrict_of_subset hSD).symm (u.val w)))
  simpa only [he, Function.comp_def] using! (L2Translation.domainShift_tendsto hD hS hSD (u.val w)).comp ha

end HotSpots.WeakArrayTranslation
