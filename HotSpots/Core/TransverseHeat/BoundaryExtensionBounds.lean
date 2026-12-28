import HotSpots.Core.TransverseHeat.BoundaryExtensionEvolution
import HotSpots.Core.TransverseHeat.BoundaryExtensionResidual
import HotSpots.Core.TransverseHeat.BoundaryExtensionInitial

/-! Quantitative bounds for the actual continuous extension, including time zero. -/
noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 400000
open Set Filter Metric Laplacian
open scoped Topology ContDiff
namespace HotSpots.BoundaryEvolution
open RadialProjection
variable {n : ℕ} {f : ℝ → ℝ} (hf : ContDiff ℝ 2 f)
  {C D E : ℝ} (hC : 0 ≤ C) (hD : 0 ≤ D) (hE : 0 ≤ E)
  (hb : ∀ x, |f x| ≤ C) (hd : ∀ x, |deriv f x| ≤ D)
  (he : ∀ x, |deriv (deriv f) x| ≤ E)
  {R : ℝ} (hR : 0 < R)

def initialMap : C(closure (ball (0 : Space n) R), ℝ) :=
  ⟨fun z => Empirical.average f z.val, (Empirical.average_contDiff hf).continuous.comp continuous_subtype_val⟩

include hR in
theorem radius_eq (hn : 0 < n) (hRn : R ^ 2 = 4 * (n : ℝ)) : R = 2 * Real.sqrt (n : ℝ) := by
  nlinarith [Real.sq_sqrt (Nat.cast_nonneg n), Real.sqrt_nonneg (n : ℝ)]

variable [CompactSpace (closure (ball (0 : Space n) R))]
local notation "V" => valueMap (n := n) hf hC hD hE hb hd he hR
local notation "Vt" => rateMap (n := n) hf hC hD hE hb hd he hR
local notation "VL" => lapMap (n := n) hf hC hD hE hb hd he hR

theorem initial_error (hn : 0 < n) (hRn : R ^ 2 = 4 * (n : ℝ))
    (z : closure (ball (0 : Space n) R)) :
    |V 0 z - initialMap hf z| ≤ (2 * C + 2 * D) * (R ^ 2 - ‖z.val‖ ^ 2) / n := by
  have hrad := radius_eq hR hn hRn
  have hs : 0 < Real.sqrt (n : ℝ) := Real.sqrt_pos.mpr (Nat.cast_pos.mpr hn)
  have hLip : ∀ x y : Space n, |Empirical.average f x - Empirical.average f y| ≤
      (2 * D / R) * ‖x - y‖ := by
    intro x y
    have hh := (EmpiricalOU.lipschitz (n := n) hf hC hD hE hb hd he hn (t := 0) (le_refl 0)).dist_le_mul x y
    change dist (EmpiricalOU.value f 0 x) (EmpiricalOU.value f 0 y) ≤ (D / Real.sqrt n) * dist x y at hh
    have hc : D / Real.sqrt n = 2 * D / R := by rw [hrad]; field_simp
    rw [hc] at hh
    simpa only [EmpiricalOU.value_zero, Real.dist_eq, dist_eq_norm, Real.norm_eq_abs] using hh
  have hz : ‖z.val‖ ≤ R := by
    have hh : z.val ∈ closedBall (0 : Space n) R := (closure_ball 0 hR.ne').subset z.property
    simpa only [mem_closedBall, dist_zero_right] using hh
  have hh := extension_initial_bound hn hR hRn hC hD (Empirical.average_bound hC hb) hLip z.val hz
  change |extension R (EmpiricalOU.value f 0) z.val - Empirical.average f z.val| ≤ _
  have hzero : EmpiricalOU.value (n := n) f 0 = Empirical.average f := funext (EmpiricalOU.value_zero f)
  rw [hzero]
  exact hh

theorem residual_bound (hn : 0 < n) (hRn : R ^ 2 = 4 * (n : ℝ))
    {M₁ M₂ : ℝ} (hM₁ : 0 ≤ M₁) (hM₂ : 0 ≤ M₂)
    (hb₁ : ∀ s, |deriv profile s| ≤ M₁) (hb₂ : ∀ s, |deriv (deriv profile) s| ≤ M₂)
    {t : ℝ} (ht : 0 ≤ t) (z : closure (ball (0 : Space n) R)) :
    |(Vt t - VL t) z| ≤
      (20 * E + 10 * D + C * (M₁ + M₂)) * (1 + R ^ 2 - ‖z.val‖ ^ 2) / n := by
  let K := (20 * E + 10 * D + C * (M₁ + M₂)) * (1 + R ^ 2 - ‖z.val‖ ^ 2) / n
  have hpos (r : ℝ) (hr : 0 < r) : |(Vt r - VL r) z| ≤ K := by
    have hh := empirical_extension_residual hf hC hD hE hb hd he hM₁ hM₂ hb₁ hb₂ hn hr z.val
    have hrad := radius_eq hR hn hRn
    rw [← hrad] at hh
    have hz : ‖z.val‖ ≤ R := by
      have hh : z.val ∈ closedBall (0 : Space n) R := (closure_ball 0 hR.ne').subset z.property
      simpa only [mem_closedBall, dist_zero_right] using hh
    have hdv := (valueMap_pointwise_deriv hf hC hD hE hb hd he hR hr z).deriv
    change deriv (fun s => extension R (EmpiricalOU.value f s) z.val) r = (Vt r) z at hdv
    change |(Vt r) z - (Δ (extension R (EmpiricalOU.value f r))) z.val| ≤ K
    rw [← hdv]
    exact hh hz
  have hc : Continuous (fun r => |(Vt r - VL r) z|) :=
    (((rateMap_continuous hf hC hD hE hb hd he hR).sub
      (lapMap_continuous hf hC hD hE hb hd he hR)).eval continuous_const).abs
  have hclosed := closure_minimal hpos (isClosed_le hc continuous_const)
  exact hclosed (by change t ∈ closure (Ioi (0 : ℝ)); rw [closure_Ioi]; exact ht)

end HotSpots.BoundaryEvolution
