import HotSpots.Core.Normalization.CoreProductInverseRatio
import HotSpots.Core.Normalization.CylinderWeightSourceDrift

/-! The forward product-to-core density change and its exact logarithmic drift. -/
noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 800000
open MeasureTheory Set Filter Metric
namespace HotSpots.CoreProduct
open Cylinder WeightedSobolev

def forwardRatio {n : ℕ} {A R : ℝ} (hA : 0 < A) (ε : ℝ) (hn : 0 < n) (hR : 0 < R)
    (a : Space n → ℝ) (z : Space (n + 1)) : ℝ :=
  normalization hA ε hn hR * Real.exp (-logarithmicRatio a z)

theorem forwardRatio_contDiff {n : ℕ} {A R : ℝ} (hA : 0 < A) (ε : ℝ) (hn : 0 < n) (hR : 0 < R)
    {a : Space n → ℝ} (ha : ContDiff ℝ 1 a) : ContDiff ℝ 1 (forwardRatio hA ε hn hR a) :=
  contDiff_const.mul (logarithmicRatio_contDiff ha).neg.exp

theorem forwardRatio_gradient {n : ℕ} {A R : ℝ} (hA : 0 < A) (ε : ℝ) (hn : 0 < n) (hR : 0 < R)
    {a : Space n → ℝ} (ha : ContDiff ℝ 1 a) (z : Space (n + 1)) :
    gradient (forwardRatio hA ε hn hR a) z =
      forwardRatio hA ε hn hR a z • (-gradient (logarithmicRatio a) z) := by
  have hh := ConditionalKernel.scalar_gradient_chain
    (((hasDerivAt_id (logarithmicRatio a z)).neg.exp).const_mul (normalization hA ε hn hR))
    ((logarithmicRatio_contDiff ha).differentiable (by norm_num) z)
  change gradient (forwardRatio hA ε hn hR a) z = _ at hh
  rw [hh]
  simp only [forwardRatio, Pi.neg_apply, id_eq, mul_neg, mul_one, neg_smul, smul_neg]

theorem forwardRatio_density {n : ℕ} {A R : ℝ} (hA : 0 < A) (ε : ℝ) (hn : 0 < n) (hR : 0 < R)
    (W : Weight (domain A (ball (0 : Space n) R))) {a : Space n → ℝ}
    (hw : (fun z => (W.density z : ℝ)) =ᵐ[volume.restrict (domain A (ball 0 R))]
      ConditionalKernel.jointDensity ε a) :
    ∀ᵐ z ∂volume.restrict (domain A (ball 0 R)),
      (W.density z : ℝ) = forwardRatio hA ε hn hR a z * ((weight hA ε hn hR).density z : ℝ) := by
  filter_upwards [weight_density hA ε hn hR, hw] with z hz hwz
  rw [hz, hwz]
  have he : Real.exp (-logarithmicRatio a z) * ConditionalKernel.jointDensity ε (fun _ => 2) z =
      ConditionalKernel.jointDensity ε a z := by
    change Real.exp (-((a (Cylinder.coordinate n z).2 - 2) * (Cylinder.coordinate n z).1)) *
      ConditionalKernel.jointDensity ε (fun _ => 2) z = ConditionalKernel.jointDensity ε a z
    simpa only [ratio, neg_mul] using ratio_density ε a z
  rw [← he]
  unfold forwardRatio
  have hN := (normalization_pos hA ε hn hR).ne'
  field_simp

theorem forwardRatio_bounds {n : ℕ} {A R : ℝ} (hA : 0 < A) (ε : ℝ) (hn : 0 < n) (hR : 0 < R)
    {a : Space n → ℝ} (ha : ContDiff ℝ 1 a) (W : Weight (domain A (ball (0 : Space n) R))) :
    ∃ C D : ℝ, (∀ᵐ z ∂W.measure, ‖forwardRatio hA ε hn hR a z‖ ≤ C) ∧
      (∀ᵐ z ∂W.measure, ‖gradient (forwardRatio hA ε hn hR a) z‖ ≤ D) := by
  have hσ := forwardRatio_contDiff hA ε hn hR ha
  obtain ⟨C, hC⟩ := (domain_bounded (isBounded_ball (x := (0 : Space n)) (r := R))).isCompact_closure.exists_bound_of_continuousOn
    hσ.continuous.continuousOn
  obtain ⟨D, hD⟩ := (domain_bounded (isBounded_ball (x := (0 : Space n)) (r := R))).isCompact_closure.exists_bound_of_continuousOn
    (continuous_gradient hσ).continuousOn
  refine ⟨C, D, ?_, ?_⟩
  · exact W.ae_iff.mpr ((ae_restrict_mem (domain_open isOpen_ball).measurableSet).mono fun z hz => hC z (subset_closure hz))
  · exact W.ae_iff.mpr ((ae_restrict_mem (domain_open isOpen_ball).measurableSet).mono fun z hz => hD z (subset_closure hz))

end HotSpots.CoreProduct
