import HotSpots.Regularity.Elliptic.RawWeakOrderAlgebra
import HotSpots.Regularity.Extension.SmoothVolumeChart

/-! Literal finite-order representatives pull back through actual smooth
volume charts by the previously proved bounded array transport. -/
noncomputable section
set_option autoImplicit false
open MeasureTheory Set Filter

namespace HotSpots.WeakArray
variable {d m : ℕ} {D : Set (Space d)} {f : Space d → ℝ}

theorem RawOrder.pullback (hf : RawOrder D m f) (T : SmoothVolumeChart d)
    (ho : IsOpen D) (hb : Bornology.IsBounded D) :
    RawOrder (T.homeomorph ⁻¹' D) m (f ∘ T.homeomorph) := by
  obtain ⟨u, hu⟩ := hf
  exact ⟨T.pullback ho hb u, (T.pullback_ae ho hb u).trans (T.congr_ae hu)⟩

end HotSpots.WeakArray
