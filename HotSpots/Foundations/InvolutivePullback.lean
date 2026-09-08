import HotSpots.Definitions

/-! Composition twice by actual involutions, with all exceptional sets
transported through a measure-preserving map. -/

noncomputable section
set_option autoImplicit false
open MeasureTheory Filter

namespace HotSpots.InvolutivePullback

variable {α E : Type*} [MeasurableSpace α] {μ : Measure α}

theorem twice_ae {S : α → α} (hp : MeasurePreserving S μ μ) (hS : ∀ x, S (S x) = x)
    (R : E → E) (hR : ∀ z, R (R z) = z) {f g h : α → E}
    (hg : g =ᵐ[μ] (fun x => R (f (S x)))) (hh : h =ᵐ[μ] (fun x => R (g (S x)))) : h =ᵐ[μ] f := by
  filter_upwards [hh, hp.quasiMeasurePreserving.ae_eq hg] with x hx hy
  simp only [Function.comp_apply] at hy
  rw [hx, hy, hR, hS]

end HotSpots.InvolutivePullback
