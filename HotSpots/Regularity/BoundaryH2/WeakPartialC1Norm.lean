import HotSpots.Regularity.BoundaryH2.WeakPartialC1Multiplier
import HotSpots.Regularity.BoundaryH2.L2RawEstimates

/-! Explicit L2 bounds for the two terms of the C1 weak product rule. -/
noncomputable section
set_option autoImplicit false
open MeasureTheory Set Filter

namespace HotSpots.L2Raw
variable {α E : Type*} [MeasurableSpace α] {μ : Measure α}
  [NormedAddCommGroup E] [InnerProductSpace ℝ E]

theorem smul_size_le {a : α → ℝ} {f : α → E} (ha : AEStronglyMeasurable a μ) (hf : MemLp f 2 μ)
    {C : ℝ} (hC : 0 ≤ C) (hb : ∀ᵐ x ∂μ, ‖a x‖ ≤ C) :
    size μ (fun x => a x • f x) ≤ C * size μ f := by
  apply size_le_mul hf (L2Composition.bounded_smul_memLp ha hf hb) hC
  filter_upwards [hb] with x hx
  rw [norm_smul]
  exact mul_le_mul_of_nonneg_right hx (norm_nonneg (f x))

end HotSpots.L2Raw

namespace HotSpots.HasWeakPartial
open L2Raw
variable {d : ℕ} {D : Set (Space d)} {v : Space d} {f g η : Space d → ℝ} {C B : ℝ}

theorem c1_derivative_size_le (ho : IsOpen D) (hη : ContDiffOn ℝ 1 η D)
    (hC : 0 ≤ C) (hB : 0 ≤ B) (hb : ∀ᵐ x ∂volume.restrict D, ‖η x‖ ≤ C)
    (hd : ∀ᵐ x ∂volume.restrict D, ‖gradient η x‖ ≤ B)
    (hf : MemLp f 2 (volume.restrict D)) (hg : MemLp g 2 (volume.restrict D)) (v : Space d) :
    size (volume.restrict D) (fun x => η x * g x + fderiv ℝ η x v * f x) ≤
      C * size (volume.restrict D) g + (B * ‖v‖) * size (volume.restrict D) f := by
  have hm := hη.continuousOn.aestronglyMeasurable (μ := volume) ho.measurableSet
  have hgm := gradient_aestronglyMeasurable_of_contDiffOn ho hη
  have hdm : AEStronglyMeasurable (fun x => fderiv ℝ η x v) (volume.restrict D) := by
    have hi : AEStronglyMeasurable (fun x => inner ℝ (gradient η x) v) (volume.restrict D) :=
      hgm.inner aestronglyMeasurable_const
    simpa only [inner_gradient_left] using hi
  have hdb : ∀ᵐ x ∂volume.restrict D, ‖fderiv ℝ η x v‖ ≤ B * ‖v‖ := by
    filter_upwards [hd] with x hx
    rw [← inner_gradient_left]
    exact (norm_inner_le_norm (𝕜 := ℝ) (gradient η x) v).trans
      (mul_le_mul_of_nonneg_right hx (norm_nonneg v))
  have h₁ := smul_size_le hm hg hC hb
  have h₂ := smul_size_le hdm hf (mul_nonneg hB (norm_nonneg v)) hdb
  have hsum := size_add_le (L2Composition.bounded_smul_memLp hm hg hb)
    (L2Composition.bounded_smul_memLp hdm hf hdb)
  simp only [smul_eq_mul] at h₁ h₂ hsum
  change size (volume.restrict D) (fun x => η x * g x + fderiv ℝ η x v * f x) ≤
    size (volume.restrict D) (fun x => η x * g x) +
      size (volume.restrict D) (fun x => fderiv ℝ η x v * f x) at hsum
  linarith

end HotSpots.HasWeakPartial
