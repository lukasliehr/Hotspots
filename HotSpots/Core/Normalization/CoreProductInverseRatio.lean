import HotSpots.Core.Normalization.CoreProductDensity
import HotSpots.Core.SpectralGap.ConditionalParameterGradients
import HotSpots.Core.Normalization.CylinderWeightDrift
import HotSpots.Core.SpectralGap.CylinderTransverseDerivative

/-! The actual inverse change of density is an admissible bounded C1 multiplier. -/
noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 600000
open MeasureTheory Set Filter Metric
namespace HotSpots.CoreProduct
open Cylinder WeightedSobolev

def logarithmicRatio {n : ℕ} (a : Space n → ℝ) (z : Space (n + 1)) : ℝ :=
  (a (transverse n z) - 2) * axial n z

def inverseRatio {n : ℕ} {A R : ℝ} (hA : 0 < A) (ε : ℝ) (hn : 0 < n) (hR : 0 < R)
    (a : Space n → ℝ) (z : Space (n + 1)) : ℝ :=
  (normalization hA ε hn hR)⁻¹ * Real.exp (logarithmicRatio a z)

theorem logarithmicRatio_contDiff {n : ℕ} {a : Space n → ℝ} (ha : ContDiff ℝ 1 a) :
    ContDiff ℝ 1 (logarithmicRatio a) :=
  ((ha.comp (transverse n).contDiff).sub contDiff_const).mul (axial n).contDiff

theorem inverseRatio_contDiff {n : ℕ} {A R : ℝ} (hA : 0 < A) (ε : ℝ) (hn : 0 < n) (hR : 0 < R)
    {a : Space n → ℝ} (ha : ContDiff ℝ 1 a) : ContDiff ℝ 1 (inverseRatio hA ε hn hR a) :=
  contDiff_const.mul (logarithmicRatio_contDiff ha).exp

theorem inverseRatio_gradient {n : ℕ} {A R : ℝ} (hA : 0 < A) (ε : ℝ) (hn : 0 < n) (hR : 0 < R)
    {a : Space n → ℝ} (ha : ContDiff ℝ 1 a) (z : Space (n + 1)) :
    gradient (inverseRatio hA ε hn hR a) z =
      inverseRatio hA ε hn hR a z • gradient (logarithmicRatio a) z := by
  exact ConditionalKernel.scalar_gradient_chain
    ((Real.hasDerivAt_exp (logarithmicRatio a z)).const_mul (normalization hA ε hn hR)⁻¹)
    ((logarithmicRatio_contDiff ha).differentiable (by norm_num) z)

private theorem cancel_exponential_ratio (q x y N : ℝ) (h : Real.exp (-q) * x = y) :
    N * x = (N * Real.exp q) * y := by
  calc
    _ = N * ((Real.exp q * Real.exp (-q)) * x) := by rw [← Real.exp_add, add_neg_cancel, Real.exp_zero, one_mul]
    _ = (N * Real.exp q) * (Real.exp (-q) * x) := by ring
    _ = _ := by rw [h]

theorem inverseRatio_density {n : ℕ} {A R : ℝ} (hA : 0 < A) (ε : ℝ) (hn : 0 < n) (hR : 0 < R)
    (W : Weight (domain A (ball (0 : Space n) R))) {a : Space n → ℝ}
    (hw : (fun z => (W.density z : ℝ)) =ᵐ[volume.restrict (domain A (ball 0 R))]
      ConditionalKernel.jointDensity ε a) :
    ∀ᵐ z ∂volume.restrict (domain A (ball 0 R)),
      ((weight hA ε hn hR).density z : ℝ) = inverseRatio hA ε hn hR a z * (W.density z : ℝ) := by
  filter_upwards [weight_density hA ε hn hR, hw] with z hz hwz
  rw [hz, hwz]
  apply cancel_exponential_ratio
  change Real.exp (-((a (Cylinder.coordinate n z).2 - 2) * (Cylinder.coordinate n z).1)) *
    ConditionalKernel.jointDensity ε (fun _ => 2) z = ConditionalKernel.jointDensity ε a z
  simpa only [ratio, neg_mul] using ratio_density ε a z

theorem inverseRatio_bounds {n : ℕ} {A R : ℝ} (hA : 0 < A) (ε : ℝ) (hn : 0 < n) (hR : 0 < R)
    {a : Space n → ℝ} (ha : ContDiff ℝ 1 a) (W : Weight (domain A (ball (0 : Space n) R))) :
    ∃ C D : ℝ, (∀ᵐ z ∂W.measure, ‖inverseRatio hA ε hn hR a z‖ ≤ C) ∧
      (∀ᵐ z ∂W.measure, ‖gradient (inverseRatio hA ε hn hR a) z‖ ≤ D) := by
  have hσ := inverseRatio_contDiff hA ε hn hR ha
  obtain ⟨C, hC⟩ := (domain_bounded (isBounded_ball (x := (0 : Space n)) (r := R))).isCompact_closure.exists_bound_of_continuousOn
    hσ.continuous.continuousOn
  obtain ⟨D, hD⟩ := (domain_bounded (isBounded_ball (x := (0 : Space n)) (r := R))).isCompact_closure.exists_bound_of_continuousOn
    (continuous_gradient hσ).continuousOn
  refine ⟨C, D, ?_, ?_⟩
  · exact W.ae_iff.mpr ((ae_restrict_mem (domain_open isOpen_ball).measurableSet).mono fun z hz => hC z (subset_closure hz))
  · exact W.ae_iff.mpr ((ae_restrict_mem (domain_open isOpen_ball).measurableSet).mono fun z hz => hD z (subset_closure hz))

end HotSpots.CoreProduct
