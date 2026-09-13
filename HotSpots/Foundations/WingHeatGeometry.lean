import HotSpots.Foundations.WingProfileClipping
import HotSpots.Foundations.ClippingParameter

/-! Quantitative axial localization and clipping-time continuity for the actual wing profile. -/
noncomputable section
set_option autoImplicit false
open Set Metric
open scoped NNReal
namespace HotSpots.Wing
open Cylinder WeakTransport

theorem length_sq (m : ℝ) : length m ^ 2 = 2 * m ^ 2 := by
  rw [length, mul_pow, Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 2)]

theorem length_ge_sqrt {m : ℝ} (hm : 1 ≤ m) : Real.sqrt m ≤ length m := by
  have hm0 : 0 ≤ m := by linarith
  have hsq := Real.sq_sqrt hm0
  have hs2 : 1 ≤ Real.sqrt (2 : ℝ) := by norm_num
  have hsm : Real.sqrt m ≤ m := by nlinarith [Real.sqrt_nonneg m]
  exact hsm.trans (by dsimp [length]; nlinarith)

theorem interior_time_bound {m z : ℝ} (hm : 0 < m)
    (hz : |z - Real.sqrt m| ≤ Real.sqrt m / 2) :
    0 ≤ z ∧ characteristicTime m z ≤ 2 / m := by
  have hs := Real.sqrt_pos.mpr hm
  have hsq := Real.sq_sqrt hm.le
  obtain ⟨hl, hu⟩ := abs_le.mp hz
  have hz0 : 0 ≤ z := by linarith
  refine ⟨hz0, ?_⟩
  have hzupper : z ≤ 2 * Real.sqrt m := by linarith
  have hsqz := pow_le_pow_left₀ hz0 hzupper 2
  change z ^ 2 / (2 * m ^ 2) ≤ 2 / m
  apply (div_le_iff₀ (by positivity : 0 < 2 * m ^ 2)).mpr
  have he : 2 / m * (2 * m ^ 2) = 4 * m := by field_simp; ring
  rw [he]
  nlinarith only [hsqz, hsq]

theorem terminal_time_bound {m z : ℝ} (hm : 0 < m) (hz : z ∈ Icc 0 (length m))
    (hnear : length m - z ≤ Real.sqrt m) :
    |characteristicTime m z - 1| ≤ 2 / Real.sqrt m := by
  have hs := Real.sqrt_pos.mpr hm
  have hsq := Real.sq_sqrt hm.le
  have hL : 0 ≤ length m := (length_pos hm).le
  have hLsq := length_sq m
  have hL2 : length m ≤ 2 * m := by
    have hh : Real.sqrt (2 : ℝ) ≤ 2 := by norm_num
    exact mul_le_mul_of_nonneg_right hh hm.le
  have hzsq := pow_le_pow_left₀ hz.1 hz.2 2
  have ht : characteristicTime m z ≤ 1 := by
    change z ^ 2 / (2 * m ^ 2) ≤ 1
    apply (div_le_iff₀ (by positivity : 0 < 2 * m ^ 2)).mpr
    nlinarith only [hzsq, hLsq]
  rw [abs_of_nonpos (sub_nonpos.mpr ht)]
  have hh := mul_le_mul hnear (show length m + z ≤ 2 * length m by linarith [hz.2])
    (by linarith [hz.1] : 0 ≤ length m + z) hs.le
  have hh2 := mul_le_mul_of_nonneg_left hL2 (show 0 ≤ 2 * Real.sqrt m by positivity)
  have hnum : 2 * m ^ 2 - z ^ 2 ≤ 4 * m * Real.sqrt m := by nlinarith only [hh, hh2, hLsq]
  change -(z ^ 2 / (2 * m ^ 2) - 1) ≤ 2 / Real.sqrt m
  have he : -(z ^ 2 / (2 * m ^ 2) - 1) = (2 * m ^ 2 - z ^ 2) / (2 * m ^ 2) := by field_simp; ring
  rw [he]
  apply (div_le_iff₀ (by positivity : 0 < 2 * m ^ 2)).mpr
  have he2 : 2 / Real.sqrt m * (2 * m ^ 2) = 4 * m * Real.sqrt m := by
    field_simp
    nlinarith only [hsq]
  rwa [he2]

theorem clipping_time_range {c t : ℝ} (hc : 0 ≤ c) (ht : 0 ≤ t) :
    Real.exp (-2 * c * t) ∈ Icc (0 : ℝ) 1 :=
  ⟨(Real.exp_pos _).le, Real.exp_le_one_iff.mpr (by nlinarith)⟩

theorem clipping_time_lipschitz {c : ℝ} (hc : 0 ≤ c) :
    LipschitzOnWith ⟨2 * c, by positivity⟩ (fun t : ℝ => Real.exp (-2 * c * t)) (Ici 0) := by
  apply (convex_Ici (0 : ℝ)).lipschitzOnWith_of_nnnorm_hasDerivWithin_le
    (fun t _ => (((hasDerivAt_id t).const_mul (-2 * c)).exp).hasDerivWithinAt)
  intro t ht
  have he := (clipping_time_range hc ht).2
  simp only [id_eq, mul_one]
  change ‖Real.exp (-2 * c * t) * (-2 * c)‖₊ ≤ ⟨2 * c, by positivity⟩
  apply NNReal.coe_le_coe.mp
  change |Real.exp (-2 * c * t) * (-2 * c)| ≤ 2 * c
  rw [abs_mul, abs_of_pos (Real.exp_pos _), abs_of_nonpos (by linarith : -2 * c ≤ 0)]
  nlinarith only [he, hc]

theorem clipped_trace_time_bound {n : ℕ} {c R s t : ℝ} {Q : ℝ≥0}
    (hc : 0 ≤ c) {q : Space n → ℝ} (hq : LipschitzOnWith Q q (closedBall 0 R))
    (hs : 0 ≤ s) (ht : 0 ≤ t) {y : Space n} (hy : y ∈ closedBall 0 R) :
    |q (Clipping.vector (Real.exp (-2 * c * s)) y) - q (Clipping.vector (Real.exp (-2 * c * t)) y)| ≤
      (Q : ℝ) * (2 * c * R) * |s - t| := by
  have hnorm := mem_closedBall_zero_iff.mp hy
  have he := (clipping_time_lipschitz hc).dist_le_mul s hs t ht
  rw [Real.dist_eq, Real.dist_eq] at he
  have hh := hq.dist_le_mul _ (Clipping.preserves_closedBall (clipping_time_range hc hs) hy)
    _ (Clipping.preserves_closedBall (clipping_time_range hc ht) hy)
  rw [Real.dist_eq, dist_eq_norm] at hh
  apply hh.trans
  calc
    _ ≤ (Q : ℝ) * (|Real.exp (-2 * c * s) - Real.exp (-2 * c * t)| * ‖y‖) :=
      mul_le_mul_of_nonneg_left (Clipping.vector_parameter_bound _ _ y) Q.coe_nonneg
    _ ≤ (Q : ℝ) * ((2 * c * |s - t|) * R) := by
      gcongr
      exact he
    _ = _ := by ring

end HotSpots.Wing
