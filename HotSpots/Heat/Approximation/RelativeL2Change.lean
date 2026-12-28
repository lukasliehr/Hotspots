import HotSpots.Barrel.RadialSpectrum.WeightRelativeDensity
import HotSpots.Heat.Approximation.DensityInnerError

/-! Canonical changes between equivalent L2 spaces with exact relative bounds. -/
noncomputable section
set_option autoImplicit false
open MeasureTheory Set Filter
open scoped NNReal

namespace HotSpots.BoundedWeight

variable {α E : Type*} [MeasurableSpace α] {μ : Measure α}
  [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  (W V : BoundedWeight μ)

def changeL2 : Lp E 2 W.measure ≃L[ℝ] Lp E 2 V.measure :=
  (W.lpEquiv E).symm.trans (V.lpEquiv E)

theorem changeL2_apply (f : Lp E 2 W.measure) :
    W.changeL2 V f = V.fromBase E (W.toBase E f) := rfl

theorem changeL2_inverse (f : Lp E 2 W.measure) : V.changeL2 W (W.changeL2 V f) = f := by
  rw [changeL2_apply, changeL2_apply, V.toBase_fromBase, W.fromBase_toBase]

theorem changeL2_ae (f : Lp E 2 W.measure) : W.changeL2 V f =ᵐ[V.measure] f :=
  (V.fromBase_ae E _).trans (V.absolutelyContinuous.ae_eq (W.toBase_ae E f))

theorem changeL2_inner (f g : Lp E 2 W.measure) :
    inner ℝ (W.changeL2 V f) (W.changeL2 V g) = ∫ x, inner ℝ (f x) (g x) ∂V.measure := by
  rw [L2.inner_def]
  exact integral_congr_ae ((W.changeL2_ae V f).and (W.changeL2_ae V g) |>.mono
    fun x hx => congrArg₂ (inner ℝ) hx.1 hx.2)

theorem changeL2_norm_sq (f : Lp E 2 W.measure) :
    ‖W.changeL2 V f‖ ^ 2 = ∫ x, ‖f x‖ ^ 2 ∂V.measure := by
  rw [← real_inner_self_eq_norm_sq, changeL2_inner]
  simp only [real_inner_self_eq_norm_sq]

theorem changeL2_inner_error {δ : ℝ} (hδ : 0 ≤ δ)
    (hclose : ∀ᵐ x ∂W.measure, |(W.relativeDensity V x : ℝ) - 1| ≤ δ)
    (f g : Lp E 2 W.measure) :
    |inner ℝ (W.changeL2 V f) (W.changeL2 V g) - inner ℝ f g| ≤ δ * ‖f‖ * ‖g‖ := by
  rw [changeL2_inner, ← W.relativeDensity_measure V]
  exact DensityPerturbation.inner_error _ (W.relativeDensity_measurable V) hδ hclose f g

theorem changeL2_square_comparison {δ : ℝ} (hδ : 0 ≤ δ)
    (hclose : ∀ᵐ x ∂W.measure, |(W.relativeDensity V x : ℝ) - 1| ≤ δ)
    (f : Lp E 2 W.measure) :
    (1 - δ) * ‖f‖ ^ 2 ≤ ‖W.changeL2 V f‖ ^ 2 ∧
      ‖W.changeL2 V f‖ ^ 2 ≤ (1 + δ) * ‖f‖ ^ 2 := by
  rw [changeL2_norm_sq, ← W.relativeDensity_measure V]
  exact DensityPerturbation.l2_square_comparison _ (W.relativeDensity_measurable V) hδ hclose f

theorem relativeDensity_close_iff {δ : ℝ} :
    (∀ᵐ x ∂W.measure, |(W.relativeDensity V x : ℝ) - 1| ≤ δ) ↔
      ∀ᵐ x ∂μ, |(V.density x : ℝ) / (W.density x : ℝ) - 1| ≤ δ := by
  rw [W.ae_iff]
  simp only [relativeDensity, NNReal.coe_div]

end HotSpots.BoundedWeight
