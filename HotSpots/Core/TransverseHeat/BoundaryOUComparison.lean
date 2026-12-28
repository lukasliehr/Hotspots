import HotSpots.Core.TransverseHeat.BoundaryExtensionDuhamel
import HotSpots.Core.TransverseHeat.BoundaryExtensionBounds
import HotSpots.Core.TransverseHeat.BallDuhamelBoundaryBound

/-! Dimension-sharp comparison of the actual ball heat with the empirical OU field. -/
noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 600000
open MeasureTheory Set Filter Metric
open scoped Topology ContDiff NNReal
namespace HotSpots.BoundaryEvolution
open RadialProjection
variable {n : ℕ} {f : ℝ → ℝ} (hf : ContDiff ℝ 2 f)
  {C D E : ℝ} (hC : 0 ≤ C) (hD : 0 ≤ D) (hE : 0 ≤ E)
  (hb : ∀ x, |f x| ≤ C) (hd : ∀ x, |deriv f x| ≤ D)
  (he : ∀ x, |deriv (deriv f) x| ≤ E)
  {R : ℝ} (hR : 0 < R)
variable [CompactSpace (closure (ball (0 : Space n) R))]
  [IsFiniteMeasure (volume.restrict (ball (0 : Space n) R))]
local notation "V" => valueMap (n := n) hf hC hD hE hb hd he hR
local notation "Vt" => rateMap (n := n) hf hC hD hE hb hd he hR
local notation "VL" => lapMap (n := n) hf hC hD hE hb hd he hR
include hf hC hD hE hb hd he hR

theorem comparison (hn : 0 < n) (hRn : R ^ 2 = 4 * (n : ℝ))
    {M₁ M₂ : ℝ} (hM₁ : 0 ≤ M₁) (hM₂ : 0 ≤ M₂)
    (hb₁ : ∀ s, |deriv profile s| ≤ M₁) (hb₂ : ∀ s, |deriv (deriv profile) s| ≤ M₂)
    {T : ℝ} (hT : 0 ≤ T) (hT1 : T ≤ 1)
    (x : closure (ball (0 : Space n) R)) (hx : ‖x.val‖ = R) :
    |OrdinaryBallHeat.heat hn hR T.toNNReal (initialMap hf) x - EmpiricalOU.value f T x.val| ≤
      9 * (2 * C + 2 * D + (20 * E + 10 * D + C * (M₁ + M₂))) / n := by
  have hbig : 4 ≤ R ^ 2 := by
    have hh : (1 : ℝ) ≤ n := by exact_mod_cast hn
    nlinarith
  have hinit (z : closure (ball (0 : Space n) R)) :
      |initialMap (n := n) (R := R) hf z - V 0 z| ≤ (2 * C + 2 * D) * (1 + R ^ 2 - ‖z.val‖ ^ 2) / n := by
    have hh := initial_error hf hC hD hE hb hd he hR hn hRn z
    change |initialMap hf z - V 0 z| ≤ _
    rw [abs_sub_comm]
    apply hh.trans
    apply div_le_div_of_nonneg_right _ (Nat.cast_nonneg n)
    exact mul_le_mul_of_nonneg_left (by linarith) (by positivity)
  have hh := OrdinaryBallHeat.duhamel_error_bound hn hR hRn (by positivity : 0 ≤ 2 * C + 2 * D)
    (by positivity : 0 ≤ 20 * E + 10 * D + C * (M₁ + M₂)) hT hT1
    (initialMap hf) (V 0) (V T) (fun r => Vt r - VL r)
    ((rateMap_continuous hf hC hD hE hb hd he hR).sub (lapMap_continuous hf hC hD hE hb hd he hR))
    (duhamel hf hC hD hE hb hd he hR hn hbig hT) hinit
    (fun r hr z => residual_bound hf hC hD hE hb hd he hR hn hRn hM₁ hM₂ hb₁ hb₂ hr.1 z) x hx
  have hboundary : V T x = EmpiricalOU.value f T x.val :=
    extension_boundary_value hR (EmpiricalOU.value f T) hx
  rwa [hboundary] at hh

end HotSpots.BoundaryEvolution
