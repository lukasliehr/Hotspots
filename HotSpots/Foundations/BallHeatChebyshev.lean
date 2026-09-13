import HotSpots.Foundations.OrdinaryBallGaussianBridge

/-! Chebyshev's inequality for the actual positive ball heat and measurable sublevel data. -/
noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 400000
open MeasureTheory Set Filter Metric
open scoped Topology NNReal
namespace HotSpots.OrdinaryBallHeat
open WeightedSobolev
variable {n : ℕ} {R : ℝ}
  [CompactSpace (closure (ball (0 : Space n) R))]
  [IsFiniteMeasure (volume.restrict (ball (0 : Space n) R))]
local notation "W" => OrdinaryNeumann.weight (ball (0 : Space n) R)

def sublevelL2 {F : Space n → ℝ} (hF : Continuous F) (c : ℝ) : ScalarL2 W :=
  ((memLp_const (1 : ℝ)).indicator (isOpen_lt hF continuous_const).measurableSet).toLp
    ({z | F z < c}.indicator (fun _ => (1 : ℝ)))

theorem sublevelL2_ae {F : Space n → ℝ} (hF : Continuous F) (c : ℝ) :
    sublevelL2 (R := R) hF c =ᵐ[(W).measure] ({z | F z < c}.indicator (fun _ => (1 : ℝ))) :=
  MemLp.coeFn_toLp _

theorem heatL2_order (hn : 0 < n) (hR : 0 < R) (t : ℝ≥0) (ht : 0 < t)
    (f g : ScalarL2 W) (hfg : ∀ᵐ z ∂(W).measure, f z ≤ g z) :
    ∀ x, heatL2 hn hR t ht f x ≤ heatL2 hn hR t ht g x := by
  apply (closureInput_order_iff W isOpen_ball isBounded_ball _ _).mp
  rw [heatL2_input, heatL2_input]
  exact neumannHeat_order W hn isOpen_ball isBounded_ball (convex_ball _ _)
    (nonempty_ball.mpr hR) t f g hfg

theorem sublevel_chebyshev (hn : 0 < n) (hR : 0 < R) (t : ℝ≥0) (ht : 0 < t)
    {F : Space n → ℝ} (hF : Continuous F)
    (f : C(closure (ball (0 : Space n) R), ℝ)) (hrep : ∀ x, f x = F x.val)
    {L : ℝ≥0} (hLip : LipschitzWith L f) {c : ℝ} (hc : 0 < c)
    (x : closure (ball (0 : Space n) R)) (hm : 3 * c / 4 ≤ heat hn hR t f x) :
    heatL2 hn hR t ht (sublevelL2 hF (c / 2)) x ≤ 32 * (t : ℝ) * (L : ℝ) ^ 2 / c ^ 2 := by
  let m := heat hn hR t f x
  let q : C(closure (ball (0 : Space n) R), ℝ) := (16 / c ^ 2) • (f - ContinuousMap.const _ m) ^ 2
  have hpoint (z : closure (ball (0 : Space n) R)) :
      ({w | F w < c / 2}.indicator (fun _ => (1 : ℝ))) z.val ≤ q z := by
    by_cases hz : F z.val < c / 2
    · rw [indicator_of_mem (s := {w : Space n | F w < c / 2}) hz]
      change 1 ≤ (16 / c ^ 2) * (f z - m) ^ 2
      have hgap : c / 4 ≤ m - f z := by rw [hrep]; dsimp [m]; linarith
      have hs := (sq_le_sq₀ (by positivity : 0 ≤ c / 4) (by linarith : 0 ≤ m - f z)).mpr hgap
      rw [div_mul_eq_mul_div]
      apply (le_div_iff₀ (sq_pos_of_pos hc)).mpr
      nlinarith
    · rw [indicator_of_notMem (s := {w : Space n | F w < c / 2}) hz]
      change 0 ≤ (16 / c ^ 2) * (f z - m) ^ 2
      positivity
  have horder := heatL2_order hn hR t ht (sublevelL2 hF (c / 2))
    (closureInput W isOpen_ball isBounded_ball q) (by
      filter_upwards [sublevelL2_ae (R := R) hF (c / 2), closureInput_ae W isOpen_ball isBounded_ball q,
        (W).ae_iff.mpr (ae_restrict_mem isOpen_ball.measurableSet)] with z hz hq hzD
      rw [hz, hq, closureExtend_apply _ (subset_closure hzD)]
      exact hpoint ⟨z, subset_closure hzD⟩) x
  rw [heatL2_continuous_input] at horder
  have hconst (a : ℝ) : heat hn hR t (ContinuousMap.const _ a) = ContinuousMap.const _ a :=
    continuousNeumannHeat_const W hn isOpen_ball isBounded_ball (convex_ball _ _)
      (nonempty_ball.mpr hR) (OrdinaryNeumann.zero_lipschitz _)
      (OrdinaryNeumann.zero_convex (domain_isBoundedConvex hR)) (OrdinaryNeumann.zero_density _) t a
  have hcenter := PositiveHeat.variance_center (heat hn hR t).toLinearMap hconst f x m
  change heat hn hR t (f ^ 2) x - m ^ 2 = heat hn hR t ((f - ContinuousMap.const _ m) ^ 2) x - (m - m) ^ 2 at hcenter
  simp only [sub_self, zero_pow (by norm_num : (2 : ℕ) ≠ 0), sub_zero] at hcenter
  have hvar := (variance hn hR f hLip t x).2
  change _ ≤ heat hn hR t ((16 / c ^ 2) • (f - ContinuousMap.const _ m) ^ 2) x at horder
  rw [map_smul, ContinuousMap.smul_apply, smul_eq_mul, ← hcenter] at horder
  calc
    _ ≤ (16 / c ^ 2) * (heat hn hR t (f ^ 2) x - m ^ 2) := horder
    _ ≤ (16 / c ^ 2) * (2 * (t : ℝ) * (L : ℝ) ^ 2) :=
      mul_le_mul_of_nonneg_left hvar (by positivity)
    _ = _ := by ring

end HotSpots.OrdinaryBallHeat
