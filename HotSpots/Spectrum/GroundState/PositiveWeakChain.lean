import HotSpots.Spectrum.GroundState.PositiveRegularization
import HotSpots.Sobolev.Calculus.SmoothMultiplier

/-! Reciprocal and logarithm weak gradients on the nonnegative cone. -/

noncomputable section
set_option autoImplicit false
open MeasureTheory Set Filter
open scoped ContDiff NNReal

namespace HotSpots

variable {d : ℕ} {K : Set (Space d)} (ho : IsOpen K) (hb : Bornology.IsBounded K)
  (hc : Convex ℝ K) (hn : K.Nonempty) {f : Space d → ℝ} {G : Space d → Space d}
  (hf : HasH1Gradient K f G) (hp : ∀ᵐ x ∂volume.restrict K, 0 ≤ f x)
  {ε : ℝ} (hε : 0 < ε)

include ho hb hc hn hf hp hε

theorem HasH1Gradient.log_nonneg :
    HasH1Gradient K (fun x => Real.log (f x + ε)) (fun x => (f x + ε)⁻¹ • G x) := by
  have h := hf.comp_bounded_c1 ho hb hc hn (C := ⟨ε⁻¹, inv_nonneg.mpr hε.le⟩)
    (PositiveRegularization.logarithm_contDiff hε) (PositiveRegularization.logarithm_deriv_bound hε)
  apply h.congr
  · filter_upwards [hp] with x hx
    exact PositiveRegularization.logarithm_of_nonneg hε hx
  · filter_upwards [hp] with x hx
    rw [(PositiveRegularization.logarithm_hasDerivAt hε (f x)).deriv,
      PositiveRegularization.coefficient_of_nonneg ε hx]

theorem HasH1Gradient.reciprocal_nonneg :
    HasH1Gradient K (fun x => (f x + ε)⁻¹) (fun x => (-((f x + ε)⁻¹) ^ 2) • G x) := by
  have h := hf.comp_bounded_c1 ho hb hc hn (C := ⟨(ε⁻¹) ^ 2, sq_nonneg _⟩)
    (PositiveRegularization.reciprocal_contDiff hε) (PositiveRegularization.reciprocal_deriv_bound hε)
  apply h.congr
  · filter_upwards [hp] with x hx
    exact PositiveRegularization.reciprocal_of_nonneg hε hx
  · filter_upwards [hp] with x hx
    rw [(PositiveRegularization.reciprocal_hasDerivAt hε (f x)).deriv,
      PositiveRegularization.coefficient_of_nonneg ε hx]

theorem HasH1Gradient.localized_reciprocal {η : Space d → ℝ} {C D : ℝ}
    (hη : ContDiff ℝ ∞ η) (hηb : ∀ᵐ x ∂volume.restrict K, ‖η x‖ ≤ C)
    (hηd : ∀ᵐ x ∂volume.restrict K, ‖gradient η x‖ ≤ D) :
    HasH1Gradient K (fun x => η x ^ 2 * (f x + ε)⁻¹)
      (fun x => (2 * η x * (f x + ε)⁻¹) • gradient η x -
        (η x ^ 2 * ((f x + ε)⁻¹) ^ 2) • G x) := by
  have h := (((hf.reciprocal_nonneg ho hb hc hn hp hε).smooth_mul hη hηb hηd).smooth_mul hη hηb hηd)
  apply h.congr
  · filter_upwards [] with x
    ring
  · filter_upwards [] with x
    module

end HotSpots
