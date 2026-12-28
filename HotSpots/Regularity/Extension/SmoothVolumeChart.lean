import HotSpots.Regularity.Extension.FiniteVolumePullbackOperator
import HotSpots.Regularity.DifferenceQuotients.GraphShearInverse

/-! Coordinate changes used by the finite extension construction. All finite
array transport is derived from the weak chain rule. -/
noncomputable section
set_option autoImplicit false
open MeasureTheory Set Filter
open scoped ContDiff

namespace HotSpots
variable {d n m : ℕ}

structure SmoothVolumeChart (d : ℕ) where
  homeomorph : Space d ≃ₜ Space d
  smooth : ContDiff ℝ ∞ homeomorph
  inverse_smooth : ContDiff ℝ ∞ homeomorph.symm
  preserving : MeasurePreserving homeomorph volume volume
  inverse_preserving : MeasurePreserving homeomorph.symm volume volume

namespace SmoothVolumeChart

def graphShear {γ : Space n → ℝ} (hγ : ContDiff ℝ ∞ γ) : SmoothVolumeChart (n + 1) :=
  ⟨GraphShear.homeomorph hγ.continuous, GraphShear.contDiff hγ,
    GraphShear.inverse_smooth hγ, GraphShear.preserving hγ.continuous,
    GraphShear.inverse_preserving hγ.continuous⟩

def refl (d : ℕ) : SmoothVolumeChart d :=
  ⟨Homeomorph.refl _, contDiff_id, contDiff_id, MeasurePreserving.id _, MeasurePreserving.id _⟩

def trans (T U : SmoothVolumeChart d) : SmoothVolumeChart d :=
  ⟨T.homeomorph.trans U.homeomorph, U.smooth.comp T.smooth,
    T.inverse_smooth.comp U.inverse_smooth, U.preserving.comp T.preserving,
    T.inverse_preserving.comp U.inverse_preserving⟩

def symm (T : SmoothVolumeChart d) : SmoothVolumeChart d :=
  ⟨T.homeomorph.symm, T.inverse_smooth, T.smooth, T.inverse_preserving, T.preserving⟩

def pullback (T : SmoothVolumeChart d) {D : Set (Space d)} (ho : IsOpen D)
    (hb : Bornology.IsBounded D) :
    WeakArray.graph D m →L[ℝ] WeakArray.graph (T.homeomorph ⁻¹' D) m :=
  VolumePullback.arrayMap T.homeomorph T.smooth T.preserving ho hb

theorem pullback_ae (T : SmoothVolumeChart d) {D : Set (Space d)} (ho : IsOpen D)
    (hb : Bornology.IsBounded D) (u : WeakArray.graph D m) :
    WeakArray.scalarMap (T.homeomorph ⁻¹' D) m (T.pullback ho hb u) =ᵐ[volume.restrict (T.homeomorph ⁻¹' D)]
      fun x => WeakArray.scalarMap D m u (T.homeomorph x) := by
  rw [pullback, VolumePullback.arrayMap_scalar]
  exact VolumePullback.scalar_ae T.homeomorph T.preserving _

theorem congr_ae (T : SmoothVolumeChart d) {D : Set (Space d)} {f g : Space d → ℝ}
    (h : f =ᵐ[volume.restrict D] g) :
    (fun x => f (T.homeomorph x)) =ᵐ[volume.restrict (T.homeomorph ⁻¹' D)]
      fun x => g (T.homeomorph x) :=
  (VolumePullback.preserving_restrict T.homeomorph T.preserving D).quasiMeasurePreserving.ae_eq h

end SmoothVolumeChart
end HotSpots
