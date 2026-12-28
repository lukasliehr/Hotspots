import HotSpots.Regularity.Extension.FiniteSmoothPairs
import HotSpots.Regularity.Extension.WeakArrayTranslationLimit
import HotSpots.Regularity.DifferenceQuotients.BoundedVolumePullback
import HotSpots.Sobolev.Cylinder.WeakTranslation

/-! Translation into a positive interior buffer and mollification give actual
finite-order smooth density on a smaller set. -/
noncomputable section
set_option autoImplicit false
open MeasureTheory Set Filter
open scoped Topology ContDiff

namespace HotSpots.WeakArray
variable {d m : ℕ} {D S : Set (Space d)}

theorem translated_density (hD : IsOpen D) (hbD : Bornology.IsBounded D) (hS : MeasurableSet S)
    (hSD : S ⊆ D) {a : ℕ → Space d} (ha : Tendsto a atTop (𝓝 0))
    (b : ℕ → ℝ) (hb : ∀ j, 0 < b j)
    (hbuffer : ∀ j x, x ∈ S → Metric.closedBall x (b j) ⊆ Translation.domain (a j) D)
    (u : graph D m) : restrict hSD u ∈ closure (smoothPairs S m) := by
  have hshift (j : ℕ) : S ⊆ Translation.domain (a j) D :=
    fun x hx => hbuffer j x hx (Metric.mem_closedBall_self (hb j).le)
  have ht := WeakArrayTranslation.restricted_tendsto hD.measurableSet hS hSD ha hshift u
  apply isClosed_closure.mem_of_tendsto ht
  apply Eventually.of_forall
  intro j
  exact restrict_mem_closure_smoothPairs (Translation.domain_open (a j) hD).measurableSet
    (VolumePullback.preimage_bounded (Homeomorph.addRight (a j)) hbD) hS (hshift j) (hb j)
    (hbuffer j) (WeakArrayTranslation.onArray (a j) u)

end HotSpots.WeakArray
