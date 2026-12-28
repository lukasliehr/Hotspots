import HotSpots.Regularity.DifferenceQuotients.WeakPartial
import HotSpots.Sobolev.Approximation.MollificationGradient

/-! Interior convolution transfers one actual distributional partial derivative
to the mollified function. No derivative across the zero-extension boundary is used. -/
noncomputable section
set_option autoImplicit false
open MeasureTheory Set Metric Filter
open scoped ContDiff

namespace HotSpots.Mollification
variable {d : ℕ} {O D : Set (Space d)} {v : Space d} {f g ρ : Space d → ℝ}

theorem fderiv_of_weakPartial (hO : MeasurableSet O) (hf : HasWeakPartial O v f g)
    (hρ : ContDiff ℝ ∞ ρ) (hc : HasCompactSupport ρ) (x : Space d)
    (hs : tsupport (fun y => ρ (x - y)) ⊆ O) :
    fderiv ℝ (mollify O ρ f) x v = mollify O ρ g x := by
  let φ : Sobolev.Test O := ⟨fun y => ρ (x - y), hρ.comp (contDiff_const.sub contDiff_id),
    hc.comp_homeomorph (Homeomorph.subLeft x), hs⟩
  have hw := hf.2.2 φ
  change (∫ y in O, f y * fderiv ℝ (fun z => ρ (x - z)) y v) =
    -(∫ y in O, g y * ρ (x - y)) at hw
  simp only [translated_kernel_fderiv hρ, mul_neg, integral_neg] at hw
  rw [mollify_fderiv_apply hO hf.1 hρ hc, mollify_integral hO]
  exact neg_injective hw

theorem weakPartial (hO : MeasurableSet O) (hbO : Bornology.IsBounded O)
    (hD : MeasurableSet D) (hf : HasWeakPartial O v f g)
    (hρ : ContDiff ℝ ∞ ρ) (hc : HasCompactSupport ρ)
    (hs : ∀ x ∈ D, tsupport (fun y => ρ (x - y)) ⊆ O) :
    HasWeakPartial D v (mollify O ρ f) (mollify O ρ g) := by
  have hw := (hasH1Gradient_test (K := D) (mollify_contDiff hO hf.1 hρ hc)
    (mollify_compactSupport hbO hc f)).weakPartial v
  apply hw.congr EventuallyEq.rfl
  filter_upwards [ae_restrict_mem hD] with x hx
  rw [inner_gradient_left, fderiv_of_weakPartial hO hf hρ hc x (hs x hx)]

end HotSpots.Mollification
