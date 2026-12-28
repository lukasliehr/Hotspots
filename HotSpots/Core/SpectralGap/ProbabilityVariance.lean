import HotSpots.Core.SpectralGap.ProbabilityOrthogonality
import HotSpots.Sobolev.WeakGradient.WeightedSobolev

/-! Actual probability variance and its equivalence with the squared
centered integral, including centering of original weak pairs. -/

noncomputable section
set_option autoImplicit false
open MeasureTheory Set Filter

namespace HotSpots.ProbabilityVariance

variable {α : Type*} [MeasurableSpace α]

def variance (μ : Measure α) (f : α → ℝ) : ℝ := (∫ x, f x ^ 2 ∂μ) - (∫ x, f x ∂μ) ^ 2

theorem variance_congr {μ : Measure α} {f g : α → ℝ} (h : f =ᵐ[μ] g) : variance μ f = variance μ g := by
  unfold variance
  rw [integral_congr_ae (h.mono fun _ hx => congrArg (fun t => t ^ 2) hx), integral_congr_ae h]

theorem variance_eq_centered {μ : Measure α} [IsProbabilityMeasure μ] {f : α → ℝ} (hf : MemLp f 2 μ) :
    variance μ f = ∫ x, (f x - ∫ y, f y ∂μ) ^ 2 ∂μ := (FiniteMean.probability_variance_eq hf).symm

theorem integral_center {μ : Measure α} [IsProbabilityMeasure μ] {f : α → ℝ} (hf : MemLp f 2 μ) :
    (∫ x, f x - ∫ y, f y ∂μ ∂μ) = 0 := by
  rw [integral_sub (hf.integrable (by norm_num)) (integrable_const _)]
  simp

theorem variance_nonneg {μ : Measure α} [IsProbabilityMeasure μ] {f : α → ℝ} (hf : MemLp f 2 μ) :
    0 ≤ variance μ f := by
  rw [variance_eq_centered hf]
  exact integral_nonneg fun _ => sq_nonneg _

def HasVarianceBound {d : ℕ} {K : Set (Space d)} (W : WeightedSobolev.Weight K) (C : ℝ) : Prop :=
  ∀ (F : Space d → ℝ) (G : Space d → Space d), HasH1Gradient K F G →
    variance W.measure F ≤ C * ∫ x, ‖G x‖ ^ 2 ∂W.measure

theorem hasVarianceBound_iff_graph {d : ℕ} {K : Set (Space d)} (W : WeightedSobolev.Weight K) (C : ℝ) :
    HasVarianceBound W C ↔ ∀ u : WeightedSobolev.graph W,
      variance W.measure (WeightedSobolev.scalarMap W u) ≤ C * WeightedSobolev.energy W u u := by
  constructor
  · intro h u
    have hu := h _ _ (WeightedSobolev.hasH1Gradient W u)
    simpa only [WeightedSobolev.energy, real_inner_self_eq_norm_sq, BoundedWeight.l2_norm_sq_integral] using hu
  · intro h F G hf
    have hu := h (WeightedSobolev.ofHasH1Gradient W hf)
    rw [variance_congr (WeightedSobolev.scalar_ofHasH1Gradient W hf), WeightedSobolev.energy,
      real_inner_self_eq_norm_sq, BoundedWeight.l2_norm_sq_integral] at hu
    rwa [integral_congr_ae ((WeightedSobolev.gradient_ofHasH1Gradient W hf).mono
      fun _ hx => congrArg (fun v => ‖v‖ ^ 2) hx)] at hu

end HotSpots.ProbabilityVariance
