import HotSpots.Foundations.GaussianDomainIntegral
import HotSpots.Foundations.EqualVolumeIntegral

/-! The Gaussian domain mass is maximized by an equal-volume ball. A direct
exponential tilt gives the dimension-dependent concentration bound. -/
noncomputable section
set_option autoImplicit false
open MeasureTheory Set Filter Metric
open scoped Topology
namespace HotSpots.EuclideanHeat

def radialKernel (d : ℕ) (t R : ℝ) : ℝ :=
  (4 * Real.pi * t) ^ (-((d : ℝ) / 2)) * Real.exp (-R ^ 2 / (4 * t))

theorem radialKernel_antitone (d : ℕ) {t r s : ℝ} (ht : 0 < t) (hr : 0 ≤ r) (hrs : r ≤ s) :
    radialKernel d t s ≤ radialKernel d t r := by
  apply mul_le_mul_of_nonneg_left _ (Real.rpow_pos_of_pos (by positivity) _).le
  apply Real.exp_le_exp.mpr
  apply div_le_div_of_nonneg_right _ (by positivity)
  nlinarith

theorem kernel_eq_radialKernel (d : ℕ) (t : ℝ) (x : Space d) :
    kernel d t x = radialKernel d t ‖x‖ := kernel_eq d t x

theorem domainIntegral_le_centered_ball {d : ℕ} {D : Set (Space d)}
    (ho : IsOpen D) (hb : Bornology.IsBounded D) {t R : ℝ} (ht : 0 < t) (hR : 0 < R)
    (x : Space d) (hv : volume D = volume (ball x R)) :
    domainIntegral D t x ≤ ∫ y in ball x R, kernel d t (x - y) := by
  apply equal_volume_integral_le ho.measurableSet measurableSet_ball
    (hb.measure_lt_top (μ := volume)).ne (isBounded_ball.measure_lt_top (μ := volume)).ne hv
    (translated_kernel_integrable d ht x).integrableOn
    (translated_kernel_integrable d ht x).integrableOn (radialKernel d t R)
  · intro y hy
    rw [kernel_eq_radialKernel]
    apply radialKernel_antitone d ht hR.le
    have hn : y ∉ ball x R := hy.2
    simpa only [mem_ball, dist_comm y x, dist_eq_norm, not_lt] using hn
  · intro y hy
    rw [kernel_eq_radialKernel]
    apply radialKernel_antitone d ht (norm_nonneg _)
    have hn := (mem_ball.mp hy.1).le
    simpa only [dist_comm y x, dist_eq_norm] using hn

theorem centered_ball_kernel_integral (d : ℕ) (t R : ℝ) (x : Space d) :
    (∫ y in ball x R, kernel d t (x - y)) = ∫ z in ball (0 : Space d) R, kernel d t z := by
  rw [← integral_indicator measurableSet_ball, ← integral_indicator measurableSet_ball]
  rw [← integral_sub_left_eq_self ((ball x R).indicator (fun y => kernel d t (x - y))) volume x]
  apply integral_congr_ae
  exact Eventually.of_forall fun z => by
    dsimp only
    have he : x - (x - z) = z := sub_sub_cancel x z
    have hm : x - z ∈ ball x R ↔ z ∈ ball (0 : Space d) R := by
      simp only [mem_ball, dist_comm (x - z) x, dist_eq_norm, he, sub_zero]
    by_cases hz : z ∈ ball (0 : Space d) R
    · rw [indicator_of_mem (hm.mpr hz), indicator_of_mem hz, he]
    · rw [indicator_of_notMem (fun h => hz (hm.mp h)), indicator_of_notMem hz]

theorem tilted_kernel_integrable (d : ℕ) {t θ : ℝ} (ht : 0 < t) (hθ : 0 ≤ θ) :
    Integrable (fun z : Space d => Real.exp (-θ * ‖z‖ ^ 2) * kernel d t z) volume := by
  by_contra hi
  have hh := tilted_kernel_mass d ht hθ
  rw [integral_undef hi] at hh
  exact (Real.rpow_pos_of_pos (by positivity : 0 < 1 + 4 * θ * t) _).ne' hh.symm

theorem ball_kernel_chernoff (d : ℕ) {t R θ : ℝ} (ht : 0 < t) (hR : 0 < R) (hθ : 0 ≤ θ) :
    (∫ z in ball (0 : Space d) R, kernel d t z) ≤
      Real.exp (θ * R ^ 2) * (1 + 4 * θ * t) ^ (-((d : ℝ) / 2)) := by
  have hi := (tilted_kernel_integrable d ht hθ).const_mul (Real.exp (θ * R ^ 2))
  calc
    _ ≤ ∫ z in ball (0 : Space d) R,
        Real.exp (θ * R ^ 2) * (Real.exp (-θ * ‖z‖ ^ 2) * kernel d t z) := by
      apply setIntegral_mono_on (kernel_integrable d ht).integrableOn hi.integrableOn measurableSet_ball
      intro z hz
      have hn : ‖z‖ < R := by simpa only [mem_ball, dist_zero_right] using hz
      have hex : 1 ≤ Real.exp (θ * R ^ 2) * Real.exp (-θ * ‖z‖ ^ 2) := by
        rw [← Real.exp_add, Real.one_le_exp_iff]
        have hs : ‖z‖ ^ 2 ≤ R ^ 2 := by nlinarith [norm_nonneg z]
        nlinarith [mul_nonneg hθ (sub_nonneg.mpr hs)]
      nlinarith [kernel_pos d ht z]
    _ ≤ ∫ z : Space d,
        Real.exp (θ * R ^ 2) * (Real.exp (-θ * ‖z‖ ^ 2) * kernel d t z) :=
      setIntegral_le_integral hi (Eventually.of_forall fun z =>
        mul_nonneg (Real.exp_pos _).le (mul_nonneg (Real.exp_pos _).le (kernel_pos d ht z).le))
    _ = _ := by rw [integral_const_mul, tilted_kernel_mass d ht hθ]

def concentrationRate (c : ℝ) : ℝ := (Real.log c - 1 + c⁻¹) / 2

theorem concentrationRate_pos {c : ℝ} (hc : 1 < c) : 0 < concentrationRate c := by
  have hc0 : 0 < c := lt_trans zero_lt_one hc
  have hne : c⁻¹ ≠ 1 := by
    intro h
    have hh := congrArg (fun a : ℝ => a⁻¹) h
    exact hc.ne' (by simpa only [inv_inv, inv_one] using hh)
  have hh := Real.log_lt_sub_one_of_pos (inv_pos.mpr hc0) hne
  rw [Real.log_inv] at hh
  unfold concentrationRate
  linarith

theorem chernoff_optimal {d : ℕ} (hd : 0 < d) {c R : ℝ} (hc : 1 < c) (hR : 0 < R) :
    let T := c * R ^ 2 / (2 * d)
    Real.exp (((c - 1) / (4 * T)) * R ^ 2) *
      (1 + 4 * ((c - 1) / (4 * T)) * T) ^ (-((d : ℝ) / 2)) =
      Real.exp (-(d : ℝ) * concentrationRate c) := by
  have hc0 : 0 < c := lt_trans zero_lt_one hc
  have hd0 : 0 < (d : ℝ) := by exact_mod_cast hd
  dsimp only
  have he : 1 + 4 * ((c - 1) / (4 * (c * R ^ 2 / (2 * d)))) * (c * R ^ 2 / (2 * d)) = c := by
    field_simp [hc0.ne', hR.ne', hd0.ne']
    <;> ring
  rw [he, Real.rpow_def_of_pos hc0, ← Real.exp_add]
  congr 1
  unfold concentrationRate
  field_simp [hc0.ne', hR.ne', hd0.ne']
  <;> ring

end HotSpots.EuclideanHeat
