import HotSpots.Core.TransverseHeat.NeumannContinuousForcing
import HotSpots.Heat.Comparison.BallHeatMonotonicity

/-! Duhamel errors controlled by the sharp boundary deficit moment. -/
noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
open MeasureTheory Set Filter Metric
open scoped Topology NNReal
namespace HotSpots.OrdinaryBallHeat
open WeightedSobolev
variable {n : ℕ} {R : ℝ}
variable [CompactSpace (closure (ball (0 : Space n) R))]
  [IsFiniteMeasure (volume.restrict (ball (0 : Space n) R))]
local notation "W" => OrdinaryNeumann.weight (ball (0 : Space n) R)

theorem heat_abs_le (hn : 0 < n) (hR : 0 < R) (t : ℝ≥0)
    (f g : C(closure (ball (0 : Space n) R), ℝ)) (hfg : ∀ x, |f x| ≤ g x) :
    ∀ x, |heat hn hR t f x| ≤ heat hn hR t g x := by
  have hu := continuousNeumannHeat_order W hn isOpen_ball isBounded_ball (convex_ball _ _)
    (nonempty_ball.mpr hR) (OrdinaryNeumann.zero_lipschitz _)
    (OrdinaryNeumann.zero_convex (domain_isBoundedConvex hR)) (OrdinaryNeumann.zero_density _)
    t f g (fun x => (le_abs_self _).trans (hfg x))
  have hl := continuousNeumannHeat_order W hn isOpen_ball isBounded_ball (convex_ball _ _)
    (nonempty_ball.mpr hR) (OrdinaryNeumann.zero_lipschitz _)
    (OrdinaryNeumann.zero_convex (domain_isBoundedConvex hR)) (OrdinaryNeumann.zero_density _)
    t (-g) f (fun x => (neg_le_neg (hfg x)).trans (neg_abs_le _))
  intro x
  apply abs_le.mpr
  exact ⟨by simpa only [heat, map_neg, ContinuousMap.neg_apply] using hl x, hu x⟩

theorem heat_deficit_eight (hn : 0 < n) (hR : 0 < R) (hRn : R ^ 2 = 4 * (n : ℝ))
    (t : ℝ≥0) (x : closure (ball (0 : Space n) R)) (hx : ‖x.val‖ = R) :
    heat hn hR t (ContinuousMap.const _ (R ^ 2) - normSquare) x ≤ 8 := by
  apply (boundary_radial_deficit hn hR t x hx).trans
  apply (div_le_iff₀ (by positivity : (0 : ℝ) < n + 2)).mpr
  nlinarith

theorem heat_residual_boundary (hn : 0 < n) (hR : 0 < R) (hRn : R ^ 2 = 4 * (n : ℝ))
    {B : ℝ} (hB : 0 ≤ B) (f : C(closure (ball (0 : Space n) R), ℝ))
    (hb : ∀ z, |f z| ≤ B * (1 + R ^ 2 - ‖z.val‖ ^ 2) / n)
    (t : ℝ≥0) (x : closure (ball (0 : Space n) R)) (hx : ‖x.val‖ = R) :
    |heat hn hR t f x| ≤ 9 * B / n := by
  let q : C(closure (ball (0 : Space n) R), ℝ) := ContinuousMap.const _ (R ^ 2) - normSquare
  have hh := heat_abs_le hn hR t f ((B / n) • (ContinuousMap.const _ 1 + q)) (fun z => by
    change |f z| ≤ (B / n) * (1 + (R ^ 2 - ‖z.val‖ ^ 2))
    convert hb z using 1 <;> ring) x
  have hconst : heat hn hR t (ContinuousMap.const _ 1) = ContinuousMap.const _ 1 :=
    continuousNeumannHeat_const W hn isOpen_ball isBounded_ball (convex_ball _ _)
      (nonempty_ball.mpr hR) (OrdinaryNeumann.zero_lipschitz _)
      (OrdinaryNeumann.zero_convex (domain_isBoundedConvex hR)) (OrdinaryNeumann.zero_density _) t 1
  rw [map_smul, map_add, hconst, ContinuousMap.smul_apply, ContinuousMap.add_apply,
    ContinuousMap.const_apply, smul_eq_mul] at hh
  have hq := heat_deficit_eight hn hR hRn t x hx
  calc
    _ ≤ (B / n) * (1 + heat hn hR t q x) := hh
    _ ≤ (B / n) * 9 := mul_le_mul_of_nonneg_left (by linarith) (div_nonneg hB (Nat.cast_nonneg n))
    _ = _ := by ring

theorem duhamel_error_bound (hn : 0 < n) (hR : 0 < R) (hRn : R ^ 2 = 4 * (n : ℝ))
    {A B T : ℝ} (hA : 0 ≤ A) (hB : 0 ≤ B) (hT : 0 ≤ T) (hT1 : T ≤ 1)
    (f v₀ vT : C(closure (ball (0 : Space n) R), ℝ))
    (F : ℝ → C(closure (ball (0 : Space n) R), ℝ)) (hF : Continuous F)
    (hduh : vT = heat hn hR T.toNNReal v₀ +
      ∫ r in (0 : ℝ)..T, heat hn hR (T - r).toNNReal (F r))
    (hinit : ∀ z, |(f - v₀) z| ≤ A * (1 + R ^ 2 - ‖z.val‖ ^ 2) / n)
    (hres : ∀ r ∈ Icc 0 T, ∀ z, |F r z| ≤ B * (1 + R ^ 2 - ‖z.val‖ ^ 2) / n)
    (x : closure (ball (0 : Space n) R)) (hx : ‖x.val‖ = R) :
    |heat hn hR T.toNNReal f x - vT x| ≤ 9 * (A + B) / n := by
  have hinit' := heat_residual_boundary hn hR hRn hA (f - v₀) hinit T.toNNReal x hx
  have hconv := continuousNeumannHeat_convolution_continuous W hn isOpen_ball isBounded_ball
    (convex_ball _ _) (nonempty_ball.mpr hR) (OrdinaryNeumann.zero_lipschitz _)
    (OrdinaryNeumann.zero_convex (domain_isBoundedConvex hR)) (OrdinaryNeumann.zero_density _) hF T
  have hi : (∫ r in (0 : ℝ)..T, heat hn hR (T - r).toNNReal (F r)) x =
      ∫ r in (0 : ℝ)..T, heat hn hR (T - r).toNNReal (F r) x :=
    ((ContinuousMap.evalCLM ℝ x).intervalIntegral_comp_comm (hconv.intervalIntegrable 0 T)).symm
  have hib : |∫ r in (0 : ℝ)..T, heat hn hR (T - r).toNNReal (F r) x| ≤ (9 * B / n) * T := by
    have hh := intervalIntegral.norm_integral_le_of_norm_le_const
      (a := 0) (b := T) (C := 9 * B / n) (f := fun r => heat hn hR (T - r).toNNReal (F r) x)
      (fun r hr => by
        have hr' : r ∈ Icc 0 T := Ioc_subset_Icc_self (uIoc_of_le hT ▸ hr)
        simpa only [Real.norm_eq_abs] using
          heat_residual_boundary hn hR hRn hB (F r) (hres r hr') (T - r).toNNReal x hx)
    simpa only [Real.norm_eq_abs, sub_zero, abs_of_nonneg hT] using hh
  have herror : heat hn hR T.toNNReal f - vT = heat hn hR T.toNNReal (f - v₀) -
      ∫ r in (0 : ℝ)..T, heat hn hR (T - r).toNNReal (F r) := by
    rw [hduh, map_sub]
    abel
  have heval := congrArg (fun w : C(closure (ball (0 : Space n) R), ℝ) => w x) herror
  simp only [ContinuousMap.sub_apply, hi] at heval
  rw [heval]
  calc
    _ ≤ |heat hn hR T.toNNReal (f - v₀) x| + |∫ r in (0 : ℝ)..T, heat hn hR (T - r).toNNReal (F r) x| := abs_sub _ _
    _ ≤ 9 * A / n + (9 * B / n) * T := add_le_add hinit' hib
    _ ≤ 9 * A / n + 9 * B / n := by
      exact add_le_add le_rfl (mul_le_of_le_one_right
        (by positivity : 0 ≤ 9 * B / (n : ℝ)) hT1)
    _ = _ := by ring

end HotSpots.OrdinaryBallHeat
