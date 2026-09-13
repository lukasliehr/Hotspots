import HotSpots.Foundations.BoundaryRadialCutoff
import HotSpots.Foundations.SmoothMultiplier

/-! Compact radial cutoffs exhausting the ball, with no tangential flux error. -/
noncomputable section
set_option autoImplicit false
open MeasureTheory Set Filter Metric
open scoped Topology ContDiff
namespace HotSpots.RadialProjection
open SphereAnalysis
variable {n : ℕ}

def interiorCutoff (R : ℝ) (k : ℕ) (z : Space n) : ℝ :=
  Real.smoothTransition (((k : ℝ) + 1) * (R ^ 2 - ‖z‖ ^ 2) - 1)

def interiorSet (R : ℝ) (k : ℕ) : Set (Space n) := {z | ‖z‖ ^ 2 ≤ R ^ 2 - 1 / ((k : ℝ) + 1)}

theorem interiorCutoff_contDiff (R : ℝ) (k : ℕ) : ContDiff ℝ ∞ (interiorCutoff (n := n) R k) := by
  unfold interiorCutoff
  exact (Real.smoothTransition.contDiff : ContDiff ℝ ∞ Real.smoothTransition).comp
    ((contDiff_const.mul (contDiff_const.sub (contDiff_norm_sq ℝ))).sub contDiff_const)

theorem interiorCutoff_bounds (R : ℝ) (k : ℕ) (z : Space n) :
    0 ≤ interiorCutoff R k z ∧ interiorCutoff R k z ≤ 1 :=
  ⟨Real.smoothTransition.nonneg _, Real.smoothTransition.le_one _⟩

theorem interiorCutoff_support (R : ℝ) (k : ℕ) : tsupport (interiorCutoff (n := n) R k) ⊆ interiorSet R k := by
  apply closure_minimal
  · intro z hz
    have hk : 0 < (k : ℝ) + 1 := by positivity
    have ha : 0 < ((k : ℝ) + 1) * (R ^ 2 - ‖z‖ ^ 2) - 1 := by
      by_contra hh
      exact hz (Real.smoothTransition.zero_of_nonpos (le_of_not_gt hh))
    have hh : 1 / ((k : ℝ) + 1) < R ^ 2 - ‖z‖ ^ 2 := (div_lt_iff₀ hk).mpr (by nlinarith)
    change ‖z‖ ^ 2 ≤ R ^ 2 - 1 / ((k : ℝ) + 1)
    linarith
  · exact isClosed_le (continuous_norm.pow 2) continuous_const

theorem interiorSet_subset_ball {R : ℝ} (hR : 0 < R) (k : ℕ) :
    interiorSet (n := n) R k ⊆ ball (0 : Space n) R := by
  intro z hz
  have hk : 0 < 1 / ((k : ℝ) + 1) := by positivity
  have hz' : ‖z‖ ^ 2 ≤ R ^ 2 - 1 / ((k : ℝ) + 1) := hz
  exact mem_ball_zero_iff.mpr ((sq_lt_sq₀ (norm_nonneg z) hR.le).mp (by linarith))

theorem interiorSet_compact {R : ℝ} (hR : 0 < R) (k : ℕ) : IsCompact (interiorSet (n := n) R k) :=
  (isCompact_closedBall (0 : Space n) R).of_isClosed_subset
    (isClosed_le (continuous_norm.pow 2) continuous_const)
    ((interiorSet_subset_ball hR k).trans ball_subset_closedBall)

theorem interiorCutoff_compactSupport {R : ℝ} (hR : 0 < R) (k : ℕ) :
    HasCompactSupport (interiorCutoff (n := n) R k) :=
  (interiorSet_compact hR k).of_isClosed_subset (isClosed_tsupport _) (interiorCutoff_support R k)

theorem interiorCutoff_tendsto_one {R : ℝ} (hR : 0 < R) {z : Space n} (hz : ‖z‖ < R) :
    Tendsto (fun k : ℕ => interiorCutoff R k z) atTop (𝓝 1) := by
  have hd : 0 < R ^ 2 - ‖z‖ ^ 2 := sub_pos.mpr ((sq_lt_sq₀ (norm_nonneg z) hR.le).mpr hz)
  obtain ⟨N, hN⟩ := exists_nat_gt (2 / (R ^ 2 - ‖z‖ ^ 2))
  apply tendsto_const_nhds.congr'
  refine (eventually_atTop.mpr ⟨N, fun k hk => ?_⟩)
  have hNk : (N : ℝ) ≤ (k : ℝ) := by exact_mod_cast hk
  have hh : 2 / (R ^ 2 - ‖z‖ ^ 2) ≤ (k : ℝ) + 1 := by linarith
  have hp := (div_le_iff₀ hd).mp hh
  exact (Real.smoothTransition.one_of_one_le (by nlinarith :
    1 ≤ ((k : ℝ) + 1) * (R ^ 2 - ‖z‖ ^ 2) - 1)).symm

theorem interiorCutoff_inner_one {R : ℝ} (hR : 0 < R) (hbig : 4 ≤ R ^ 2)
    (k : ℕ) {z : Space n} (hz : ‖z‖ ≤ R / 2) :
    interiorCutoff R k =ᶠ[𝓝 z] (fun _ : Space n => 1) := by
  have hs := (sq_le_sq₀ (norm_nonneg z) (by positivity : 0 ≤ R / 2)).mpr hz
  have hd : 3 ≤ R ^ 2 - ‖z‖ ^ 2 := by nlinarith
  have ha : 1 < ((k : ℝ) + 1) * (R ^ 2 - ‖z‖ ^ 2) - 1 := by
    nlinarith [mul_nonneg (Nat.cast_nonneg k : (0 : ℝ) ≤ k) (show 0 ≤ R ^ 2 - ‖z‖ ^ 2 by linarith)]
  have hc : Continuous (fun w : Space n => ((k : ℝ) + 1) * (R ^ 2 - ‖w‖ ^ 2) - 1) := by fun_prop
  filter_upwards [hc.continuousAt.eventually (eventually_gt_nhds ha)] with w hw
  exact Real.smoothTransition.one_of_one_le hw.le

theorem interiorCutoff_gradient_orthogonal {R : ℝ} (hR : 0 < R) (hbig : 4 ≤ R ^ 2)
    {F : Space n → ℝ} (hF : ∀ z, R / 2 < ‖z‖ → inner ℝ z (gradient F z) = 0)
    (k : ℕ) (z : Space n) : inner ℝ (gradient (interiorCutoff R k) z) (gradient F z) = 0 := by
  by_cases hz : ‖z‖ ≤ R / 2
  · have he := interiorCutoff_inner_one hR hbig k hz
    unfold gradient
    rw [he.fderiv_eq]
    simp
  · have hzo : R / 2 < ‖z‖ := lt_of_not_ge hz
    have hzne : z ≠ 0 := norm_pos_iff.mp (lt_trans (by positivity) hzo)
    let B := fun r : ℝ => Real.smoothTransition (((k : ℝ) + 1) * (R ^ 2 - r ^ 2) - 1)
    have hB : ContDiff ℝ ∞ B := by dsimp [B]; fun_prop
    change inner ℝ (gradient (fun w : Space n => B ‖w‖) z) (gradient F z) = 0
    rw [Barrel.radial_gradient_normalize (hB.differentiable (by simp)) (fun _ => rfl) hzne,
      real_inner_smul_left, SphereAnalysis.normalize, real_inner_smul_left, hF z hzo]
    ring

end HotSpots.RadialProjection
