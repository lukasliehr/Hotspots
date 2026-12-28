import HotSpots.Core.SpectralGap.ConditionalHessianBound
import HotSpots.Core.SpectralGap.LocalRademacher

/-! The conditional marginal Hessian identity and dimension bound hold
almost everywhere for locally C1,1 parameters on an open set. Local
Lipschitz continuity of the gradient supplies its a.e. derivative. -/

noncomputable section
set_option autoImplicit false
open MeasureTheory Set Filter
open scoped Topology

namespace HotSpots.ConditionalKernel

variable {n : ℕ} {A : ℝ} (hA : 0 < A) (ε : ℝ)
  {B : Set (Space n)} {a : Space n → ℝ}

theorem differentiable_near (ho : IsOpen B) (ha : DifferentiableOn ℝ a B)
    {y : Space n} (hy : y ∈ B) : ∀ᶠ z in 𝓝 y, DifferentiableAt ℝ a z :=
  mem_of_superset (ho.mem_nhds hy) (fun z hz => (ha z hz).differentiableAt (ho.mem_nhds hz))

include hA in
theorem marginal_hessian_ae (ho : IsOpen B) (ha : DifferentiableOn ℝ a B)
    (hLip : LocallyLipschitzOn B (gradient a)) :
    ∀ᵐ y ∂volume.restrict B,
      HasFDerivAt (gradient (marginalPotential A ε a))
        (marginalHessian A ε a y (fderiv ℝ (gradient a) y)) y := by
  filter_upwards [locallyLipschitzOn_ae_differentiableAt ho hLip,
    ae_restrict_mem ho.measurableSet] with y hd hy
  exact marginal_gradient_hasFDerivAt hA ε (differentiable_near ho ha hy) hd.hasFDerivAt

include hA in
theorem marginal_hessian_dimension_lower_ae (ho : IsOpen B) (ha : DifferentiableOn ℝ a B)
    (hLip : LocallyLipschitzOn B (gradient a)) (K₁ K₂ : ℝ)
    (hH : ∀ᵐ y ∂volume.restrict B, ‖fderiv ℝ (gradient a) y‖ ≤ K₂ / n)
    (hg : ∀ y ∈ B, ‖gradient a y‖ ≤ K₁ / Real.sqrt n) :
    ∀ᵐ y ∂volume.restrict B, ∀ v : Space n,
      (2 - (A * K₂ + A ^ 2 * K₁ ^ 2) / n) * ‖v‖ ^ 2 ≤
        inner ℝ (fderiv ℝ (gradient (marginalPotential A ε a)) y v) v := by
  filter_upwards [locallyLipschitzOn_ae_differentiableAt ho hLip,
    hH, ae_restrict_mem ho.measurableSet] with y hd hHy hy
  exact marginal_hessian_dimension_lower hA ε (differentiable_near ho ha hy) hd K₁ K₂ hHy (hg y hy)

end HotSpots.ConditionalKernel
