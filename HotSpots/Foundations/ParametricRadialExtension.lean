import HotSpots.Foundations.BoundaryCutoffLaplacian
import HotSpots.Foundations.BarrelRadialFunction

/-! Joint continuity of radial extensions and their actual Laplacians. -/
noncomputable section
set_option autoImplicit false
open Set Filter Metric Laplacian InnerProductSpace
open scoped Topology ContDiff
namespace HotSpots.RadialProjection
open SphereAnalysis
variable {n : ℕ} {R : ℝ}

theorem extension_joint_continuous (hR : 0 < R) {F : ℝ → Space n → ℝ}
    (hF : Continuous (fun q : ℝ × Space n => F q.1 q.2)) :
    Continuous (fun q : ℝ × Space n => extension R (F q.1) q.2) := by
  apply continuous_iff_continuousAt.mpr
  intro q
  by_cases hz : ‖q.2‖ < R / 4
  · have hlocal : (fun p : ℝ × Space n => extension R (F p.1) p.2) =ᶠ[𝓝 q] (fun _ => 0) := by
      filter_upwards [continuous_snd.norm.continuousAt.eventually (eventually_lt_nhds hz)] with p hp
      rw [extension, cutoff_zero hR hp.le, zero_mul]
    exact continuousAt_const.congr hlocal.symm
  · have hz0 : q.2 ≠ 0 := norm_pos_iff.mp (lt_of_lt_of_le (by positivity) (le_of_not_gt hz))
    exact ((cutoff_contDiff hR).continuous.continuousAt.comp continuous_snd.continuousAt).mul
      (hF.continuousAt.comp (continuous_fst.continuousAt.prodMk
        ((project_contDiffAt R hz0).continuousAt.comp continuous_snd.continuousAt)))

theorem pullback_laplacian_formula {F : Space n → ℝ} (hF : ContDiff ℝ 2 F)
    (R : ℝ) {z : Space n} (hz : z ≠ 0) :
    (Δ (pullback R F)) z = (R / ‖z‖) ^ 2 *
      ((Δ F) (project R z) - inner ℝ (normalize z)
        (fderiv ℝ (gradient F) (project R z) (normalize z))) -
      R / ‖z‖ ^ 2 * ((n : ℝ) - 1) * inner ℝ (normalize z) (gradient F (project R z)) := by
  let u : Polar.UnitSphere n := ⟨normalize z, normalize_mem_sphere hz⟩
  have hh := pullback_laplacian hF R (norm_pos_iff.mpr hz) u
  rw [show ‖z‖ • (u : Space n) = z from norm_smul_normalize z] at hh
  exact hh

theorem extension_laplacian_formula {F : Space n → ℝ} (hR : 0 < R)
    (hF : ContDiff ℝ 2 F) {z : Space n} (hz : z ≠ 0) :
    (Δ (extension R F)) z = cutoff R z * (Δ (pullback R F)) z +
      F (project R z) * (Δ (cutoff R)) z := by
  let u : Polar.UnitSphere n := ⟨normalize z, normalize_mem_sphere hz⟩
  have hh := extension_laplacian hR (norm_pos_iff.mpr hz) hF u
  rw [show ‖z‖ • (u : Space n) = z from norm_smul_normalize z] at hh
  exact hh

theorem extension_laplacian_joint_continuous (hR : 0 < R) {F : ℝ → Space n → ℝ}
    (hF2 : ∀ t, ContDiff ℝ 2 (F t))
    (hF : Continuous (fun q : ℝ × Space n => F q.1 q.2))
    (hG : Continuous (fun q : ℝ × Space n => gradient (F q.1) q.2))
    (hH : Continuous (fun q : ℝ × Space n × Space n => fderiv ℝ (gradient (F q.1)) q.2.1 q.2.2))
    (hL : Continuous (fun q : ℝ × Space n => (Δ (F q.1)) q.2)) :
    Continuous (fun q : ℝ × Space n => (Δ (extension R (F q.1))) q.2) := by
  apply continuous_iff_continuousAt.mpr
  intro q
  by_cases hz : ‖q.2‖ < R / 4
  · have hlocal : (fun p : ℝ × Space n => (Δ (extension R (F p.1))) p.2) =ᶠ[𝓝 q] (fun _ => 0) := by
      filter_upwards [continuous_snd.norm.continuousAt.eventually (eventually_lt_nhds hz)] with p hp
      rw [(laplacian_congr_nhds (extension_eventually_zero hR (F p.1) hp)).eq_of_nhds]
      simp
    exact continuousAt_const.congr hlocal.symm
  · have hz0 : q.2 ≠ 0 := norm_pos_iff.mp (lt_of_lt_of_le (by positivity) (le_of_not_gt hz))
    have hnorm : ContinuousAt (fun p : ℝ × Space n => ‖p.2‖) q := continuous_snd.norm.continuousAt
    have hnorm0 : ‖q.2‖ ≠ 0 := norm_ne_zero_iff.mpr hz0
    have hN : ContinuousAt (fun p : ℝ × Space n => normalize p.2) q :=
      (hnorm.inv₀ hnorm0).smul continuous_snd.continuousAt
    have hP : ContinuousAt (fun p : ℝ × Space n => project R p.2) q := hN.const_smul R
    have hFP := hF.continuousAt.comp (continuous_fst.continuousAt.prodMk hP)
    have hGP := hG.continuousAt.comp (continuous_fst.continuousAt.prodMk hP)
    have hHP := hH.continuousAt.comp (continuous_fst.continuousAt.prodMk (hP.prodMk hN))
    have hLP := hL.continuousAt.comp (continuous_fst.continuousAt.prodMk hP)
    have hformula : ContinuousAt (fun p : ℝ × Space n =>
        cutoff R p.2 * ((R / ‖p.2‖) ^ 2 * ((Δ (F p.1)) (project R p.2) -
          inner ℝ (normalize p.2) (fderiv ℝ (gradient (F p.1)) (project R p.2) (normalize p.2))) -
          R / ‖p.2‖ ^ 2 * ((n : ℝ) - 1) * inner ℝ (normalize p.2) (gradient (F p.1) (project R p.2))) +
        F p.1 (project R p.2) * (Δ (cutoff R)) p.2) q :=
      (((cutoff_contDiff hR).continuous.continuousAt.comp continuous_snd.continuousAt).mul
        (((continuousAt_const.div hnorm hnorm0).pow 2).mul (hLP.sub (hN.inner hHP)) |>.sub
          (((continuousAt_const.div (hnorm.pow 2) (pow_ne_zero 2 hnorm0)).mul continuousAt_const).mul (hN.inner hGP)))).add
        (hFP.mul ((Barrel.ambient_laplacian_continuous ((cutoff_contDiff hR).of_le (by decide))).continuousAt.comp continuous_snd.continuousAt))
    apply hformula.congr
    filter_upwards [continuous_snd.continuousAt.eventually_ne hz0] with p hp
    rw [extension_laplacian_formula hR (hF2 p.1) hp, pullback_laplacian_formula (hF2 p.1) R hp]

end HotSpots.RadialProjection
