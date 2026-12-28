import HotSpots.Heat.Approximation.RelativeOperatorChange
import HotSpots.Heat.Approximation.UniformNeumannEuler
import HotSpots.Heat.Approximation.OperatorPowerLimits

/-! Exact Euler errors for heat operators transported between weights. -/
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 800000
open MeasureTheory Set Filter
open scoped Topology NNReal

namespace HotSpots.WeightedSobolev

variable {d : ℕ} {D : Set (Space d)} (W V : Weight D) (hd : 0 < d)
  (ho : IsOpen D) (hb : Bornology.IsBounded D) (hc : Convex ℝ D) (hn : D.Nonempty)

def changedHeat (t : ℝ≥0) : ScalarL2 W →L[ℝ] ScalarL2 W :=
  W.conjugateL2 V (neumannHeat V hd ho hb hc hn t)

theorem changedHeat_apply (t : ℝ≥0) (f : ScalarL2 W) :
    changedHeat W V hd ho hb hc hn t f =
      V.changeL2 W (neumannHeat V hd ho hb hc hn t (W.changeL2 V f)) := rfl

theorem changedHeat_ae (t : ℝ≥0) (f : ScalarL2 W) :
    changedHeat W V hd ho hb hc hn t f =ᵐ[W.measure]
      neumannHeat V hd ho hb hc hn t (W.changeL2 V f) :=
  V.changeL2_ae W _

theorem conjugate_neumannStep (h : ℝ) (hh : 0 < h) :
    W.conjugateL2 V (neumannStep V h hh) = changedStep W V h hh := by
  apply ContinuousLinearMap.ext
  intro f
  exact (changedStep_apply W V h hh f).symm

theorem neumannHeat_euler_opNorm (t : ℝ≥0) (ht : 0 < t) (N : ℕ) :
    ‖neumannStep W ((t : ℝ) / (N + 1)) (div_pos ht (by positivity)) ^ (N + 1) -
      neumannHeat W hd ho hb hc hn t‖ ≤ Spectral.eulerError N := by
  apply ContinuousLinearMap.opNorm_le_bound _ (Spectral.eulerError_nonneg N)
  intro f
  simpa only [sub_apply, FunLike.coe_pow_eq_iterate] using
    neumannHeat_uniform_euler W hd ho hb hc hn t ht N f

theorem changedHeat_euler_opNorm {δ : ℝ} (hδ : 0 ≤ δ) (hsmall : δ < 1)
    (hclose : ∀ᵐ x ∂W.measure, |(W.relativeDensity V x : ℝ) - 1| ≤ δ)
    (t : ℝ≥0) (ht : 0 < t) (N : ℕ) :
    ‖changedStep W V ((t : ℝ) / (N + 1)) (div_pos ht (by positivity)) ^ (N + 1) -
      changedHeat W V hd ho hb hc hn t‖ ≤ weightComparisonConstant δ * Spectral.eulerError N := by
  have he := W.conjugateL2_norm V hδ hsmall hclose
    (neumannStep V ((t : ℝ) / (N + 1)) (div_pos ht (by positivity)) ^ (N + 1) -
      neumannHeat V hd ho hb hc hn t)
  rw [BoundedWeight.conjugateL2_sub, BoundedWeight.conjugateL2_pow, conjugate_neumannStep] at he
  exact he.trans (mul_le_mul_of_nonneg_left
    (neumannHeat_euler_opNorm V hd ho hb hc hn t ht N) (Real.sqrt_nonneg _))

theorem changedStep_power_difference {δ : ℝ} (hδ : 0 ≤ δ) (hsmall : δ < 1)
    (hclose : ∀ᵐ x ∂W.measure, |(W.relativeDensity V x : ℝ) - 1| ≤ δ)
    (h : ℝ) (hh : 0 < h) (N : ℕ) :
    ‖changedStep W V h hh ^ N - neumannStep W h hh ^ N‖ ≤
      (N : ℝ) * weightComparisonConstant δ * (2 * δ / (1 - δ)) := by
  apply OperatorLimit.pow_difference_norm _ _ (Real.sqrt_nonneg _) (by positivity)
  · exact changedStep_pow_opNorm W V hδ hsmall hclose h hh
  · intro k
    exact OperatorLimit.powers_norm_le_one _ (Variational.stepResolvent_norm_le_one _ _ h hh) k
  · exact changedStep_difference_opNorm W V hδ hsmall hclose h hh

end HotSpots.WeightedSobolev
