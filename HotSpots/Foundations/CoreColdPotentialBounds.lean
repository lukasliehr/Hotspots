import HotSpots.Foundations.CoreColdGeometry
import HotSpots.Foundations.ConditionalDensities

/-! Explicit Lipschitz and diameter constants for the half core. -/
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 200000
open Set Metric
open scoped NNReal
namespace HotSpots.CoreCold
open Cylinder

def halfPotential {n : ℕ} (ε : ℝ) (a : Space n → ℝ) (z : Space (n + 1)) : ℝ :=
  a (transverse n z) * axial n z + ε * (axial n z) ^ 2 + ‖transverse n z‖ ^ 2

theorem halfPotential_density {n : ℕ} (ε : ℝ) (a : Space n → ℝ) (z : Space (n + 1)) :
    ConditionalKernel.jointDensity ε a z = Real.exp (-halfPotential ε a z) := by
  unfold ConditionalKernel.jointDensity ConditionalKernel.gaussianFactor IntervalPerturbation.density
  rw [← Real.exp_add]
  congr 1
  change _ = -(a (coordinate n z).2 * (coordinate n z).1 + ε * (coordinate n z).1 ^ 2 + ‖(coordinate n z).2‖ ^ 2)
  ring

theorem norm_square_difference {n : ℕ} {x y : Space n} {R : ℝ}
    (hx : ‖x‖ ≤ R) (hy : ‖y‖ ≤ R) :
    |‖x‖ ^ 2 - ‖y‖ ^ 2| ≤ 2 * R * ‖x - y‖ := by
  have he : ‖x‖ ^ 2 - ‖y‖ ^ 2 = (‖x‖ - ‖y‖) * (‖x‖ + ‖y‖) := by ring
  rw [he, abs_mul, abs_of_nonneg (add_nonneg (norm_nonneg _) (norm_nonneg _))]
  have hh := mul_le_mul (abs_norm_sub_norm_le x y) (add_le_add hx hy)
    (add_nonneg (norm_nonneg _) (norm_nonneg _)) (norm_nonneg (x - y))
  nlinarith

theorem halfPotential_difference {n : ℕ} {A R b ε : ℝ} (hA : 0 ≤ A) (hR : 0 ≤ R)
    (hb : 0 ≤ b) (hε : 0 ≤ ε) {a : Space n → ℝ} {K : ℝ≥0}
    (ha : ∀ y ∈ closedBall 0 R, a y ∈ Icc 0 b)
    (hK : LipschitzOnWith K a (closedBall 0 R))
    {z w : Space (n + 1)} (hz : z ∈ domain A (ball 0 R)) (hw : w ∈ domain A (ball 0 R)) :
    |halfPotential ε a z - halfPotential ε a w| ≤
      (b + A * (K : ℝ) + 2 * ε * A + 2 * R) * ‖z - w‖ := by
  have hzR : transverse n z ∈ closedBall 0 R := ball_subset_closedBall hz.2
  have hwR : transverse n w ∈ closedBall 0 R := ball_subset_closedBall hw.2
  have hdz : |axial n z - axial n w| ≤ ‖z - w‖ := by
    simpa only [map_sub, Real.norm_eq_abs] using axial_norm_le n (z - w)
  have hdy : ‖transverse n z - transverse n w‖ ≤ ‖z - w‖ := by
    simpa only [map_sub] using transverse_norm_le n (z - w)
  have hLip := hK.dist_le_mul _ hzR _ hwR
  rw [Real.dist_eq, dist_eq_norm] at hLip
  have haDiff : |a (transverse n z) - a (transverse n w)| ≤ (K : ℝ) * ‖z - w‖ :=
    hLip.trans (mul_le_mul_of_nonneg_left hdy K.coe_nonneg)
  have hxz : |axial n z| ≤ A := by
    have hx : 0 < axial n z := hz.1.1
    rw [abs_of_pos hx]; exact hz.1.2.le
  have hxw : |axial n w| ≤ A := by
    have hx : 0 < axial n w := hw.1.1
    rw [abs_of_pos hx]; exact hw.1.2.le
  have haw : |a (transverse n w)| ≤ b := by
    rw [abs_of_nonneg (ha _ hwR).1]
    exact (ha _ hwR).2
  have hprod : |a (transverse n z) * axial n z - a (transverse n w) * axial n w| ≤
      (b + A * (K : ℝ)) * ‖z - w‖ := by
    have he : a (transverse n z) * axial n z - a (transverse n w) * axial n w =
        (a (transverse n z) - a (transverse n w)) * axial n z +
          a (transverse n w) * (axial n z - axial n w) := by ring
    rw [he]
    have h₁ := mul_le_mul haDiff hxz (abs_nonneg _) (mul_nonneg K.coe_nonneg (norm_nonneg _))
    have h₂ := mul_le_mul haw hdz (abs_nonneg _) hb
    have ht := abs_add_le ((a (transverse n z) - a (transverse n w)) * axial n z)
      (a (transverse n w) * (axial n z - axial n w))
    rw [abs_mul, abs_mul] at ht
    nlinarith
  have hxq : |(axial n z) ^ 2 - (axial n w) ^ 2| ≤ 2 * A * ‖z - w‖ := by
    have he : (axial n z) ^ 2 - (axial n w) ^ 2 =
        (axial n z - axial n w) * (axial n z + axial n w) := by ring
    rw [he, abs_mul]
    have hsum := (abs_add_le (axial n z) (axial n w)).trans (add_le_add hxz hxw)
    nlinarith [mul_le_mul hdz hsum (abs_nonneg _) (norm_nonneg (z - w))]
  have hyq := (norm_square_difference (mem_closedBall_zero_iff.mp hzR)
    (mem_closedBall_zero_iff.mp hwR)).trans (mul_le_mul_of_nonneg_left hdy (by positivity : 0 ≤ 2 * R))
  have he : halfPotential ε a z - halfPotential ε a w =
      (a (transverse n z) * axial n z - a (transverse n w) * axial n w) +
      ε * ((axial n z) ^ 2 - (axial n w) ^ 2) +
      (‖transverse n z‖ ^ 2 - ‖transverse n w‖ ^ 2) := by unfold halfPotential; ring
  rw [he]
  have ht₁ := abs_add_le (a (transverse n z) * axial n z - a (transverse n w) * axial n w)
    (ε * ((axial n z) ^ 2 - (axial n w) ^ 2))
  have ht₂ := abs_add_le ((a (transverse n z) * axial n z - a (transverse n w) * axial n w) +
    ε * ((axial n z) ^ 2 - (axial n w) ^ 2)) (‖transverse n z‖ ^ 2 - ‖transverse n w‖ ^ 2)
  rw [abs_mul, abs_of_nonneg hε] at ht₁
  nlinarith [mul_le_mul_of_nonneg_left hxq hε]

theorem halfPotential_lipschitz {n : ℕ} {A R b ε : ℝ} (hA : 0 ≤ A) (hR : 0 ≤ R)
    (hb : 0 ≤ b) (hε : 0 ≤ ε) {a : Space n → ℝ} {K : ℝ≥0}
    (ha : ∀ y ∈ closedBall 0 R, a y ∈ Icc 0 b)
    (hK : LipschitzOnWith K a (closedBall 0 R)) :
    LipschitzOnWith ⟨b + A * (K : ℝ) + 2 * ε * A + 2 * R, by positivity⟩
      (halfPotential ε a) (domain A (ball 0 R)) := by
  apply LipschitzOnWith.of_dist_le_mul
  intro z hz w hw
  rw [Real.dist_eq, dist_eq_norm]
  change |halfPotential ε a z - halfPotential ε a w| ≤
    (b + A * (K : ℝ) + 2 * ε * A + 2 * R) * ‖z - w‖
  exact halfPotential_difference hA hR hb hε ha hK hz hw

theorem halfCore_diameter {n : ℕ} {A R : ℝ} (hA : 0 ≤ A) (hR : 0 ≤ R)
    {z w : Space (n + 1)} (hz : z ∈ domain A (ball 0 R)) (hw : w ∈ domain A (ball 0 R)) :
    ‖z - w‖ ≤ A + 2 * R := by
  have hzR : ‖transverse n z‖ ≤ R := (mem_ball_zero_iff.mp hz.2).le
  have hwR : ‖transverse n w‖ ≤ R := (mem_ball_zero_iff.mp hw.2).le
  have hdy := (norm_sub_le (transverse n z) (transverse n w)).trans (add_le_add hzR hwR)
  have hza : axial n z ∈ Ioo 0 A := hz.1
  have hwa : axial n w ∈ Ioo 0 A := hw.1
  have hx : |axial n z - axial n w| ≤ A := abs_le.mpr ⟨by linarith [hza.1, hwa.2], by linarith [hza.2, hwa.1]⟩
  have he := norm_sq_split n (z - w)
  change ‖z - w‖ ^ 2 = ‖axial n (z - w)‖ ^ 2 + ‖transverse n (z - w)‖ ^ 2 at he
  rw [map_sub, map_sub, Real.norm_eq_abs, sq_abs] at he
  have hx2 := (sq_le_sq₀ (abs_nonneg _) hA).mpr hx
  rw [sq_abs] at hx2
  nlinarith [norm_nonneg (z - w), norm_nonneg (transverse n z - transverse n w), mul_nonneg hA hR]

end HotSpots.CoreCold
