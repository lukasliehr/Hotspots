import HotSpots.Wings.Transport.WingProfileUniqueness

/-! Uniform clipping approximation for the identified actual profile. -/

noncomputable section
set_option autoImplicit false
open MeasureTheory Set Filter Metric
open scoped Topology NNReal

namespace HotSpots.Wing
open Cylinder WeakTransport

theorem characteristicTime_length {m : ℝ} (hm : 0 < m) :
    characteristicTime m (length m) = 1 := by
  unfold characteristicTime length
  rw [mul_pow, Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 2)]
  exact div_self (by positivity)

theorem profile_clipping_error
    {n : ℕ} (hn : 0 < n) {c m Q : ℝ≥0} (hm : 0 < (m : ℝ))
    (hlarge : 4 * (c : ℝ) * (2 * Real.sqrt n) ^ 2 ≤ (m : ℝ) ^ 2)
    (hb : LipschitzOnWith (12 * c)
      (fun y : Space n => (radial (c : ℝ) (m : ℝ) y)⁻¹ • gradient (excessSum (c : ℝ)) y)
      (closedBall 0 (2 * Real.sqrt n)))
    {core F : Space (n + 1) → ℝ}
    (hq : LipschitzOnWith Q (fun y => core (point n (4, y)))
      (closedBall (0 : Space n) (2 * Real.sqrt n)))
    (hF : HasProfile m core
      (fun z y => core (point n (4,
        (characteristicFlow (R := ⟨2 * Real.sqrt n, by positivity⟩) hb m (length m)).toFun
          (characteristicTime m z) y))) F) :
    ∀ z ∈ Icc 0 (length m), ∀ y ∈ closedBall (0 : Space n) (2 * Real.sqrt n),
      |F (point n (4 + z, y)) -
        core (point n (4, Clipping.vector (Real.exp (-2 * (c : ℝ) * characteristicTime m z)) y))| ≤
          (Q : ℝ) * (8 * (c : ℝ) ^ 2 * (2 * Real.sqrt n) ^ 3 / (m : ℝ) ^ 2) *
            Real.exp (12 * (c : ℝ)) := by
  let R : ℝ≥0 := ⟨2 * Real.sqrt n, by positivity⟩
  obtain ⟨hb', _hr, _hrad, herror⟩ := actual_wingFlow_profile_error hn hm
    (R := R) (T := ⟨characteristicTime m (length m), characteristicTime_nonneg _ _⟩)
    (CoreMarginal.radius_pos hn) hlarge hq
  intro z hz y hy
  have ht : characteristicTime m z ∈ Icc (0 : ℝ) 1 := by
    refine ⟨characteristicTime_nonneg _ _, ?_⟩
    simpa only [characteristicTime_length hm] using characteristicTime_le (m := (m : ℝ)) hz
  rw [hF.right_eq z hz y hy]
  have hflow := herror y hy (characteristicTime m z)
    ⟨characteristicTime_nonneg _ _, characteristicTime_le hz⟩
  have hsame : (characteristicFlow (R := R) hb (m : ℝ) (length m)).toFun =
      (ballBackwardFlow hb' (characteristicTime_nonneg (m : ℝ) (length m))).toFun := rfl
  rw [hsame]
  apply hflow.trans
  change (Q : ℝ) * ((8 * (c : ℝ) ^ 2 * (R : ℝ) ^ 3 / (m : ℝ) ^ 2) *
    characteristicTime m z * Real.exp ((12 * (c : ℝ)) * characteristicTime m z)) ≤ _
  calc
    _ ≤ (Q : ℝ) * ((8 * (c : ℝ) ^ 2 * (R : ℝ) ^ 3 / (m : ℝ) ^ 2) *
        1 * Real.exp ((12 * (c : ℝ)) * 1)) := by gcongr <;> exact ht.2
    _ = _ := by
      rw [show (R : ℝ) = 2 * Real.sqrt n from rfl]
      simp only [mul_one]
      ring

theorem profile_clipping_error_tendsto (c R Q : ℝ) :
    Tendsto (fun m : ℕ => Q * (8 * c ^ 2 * R ^ 3 / (m : ℝ) ^ 2) * Real.exp (12 * c))
      atTop (𝓝 0) := by
  simpa only [mul_zero, zero_mul] using
    ((wingFlowError_tendsto c R).const_mul Q).mul_const (Real.exp (12 * c))

theorem profile_clipping_error_tendsto_real (c R Q : ℝ) :
    Tendsto (fun m : ℝ => Q * (8 * c ^ 2 * R ^ 3 / m ^ 2) * Real.exp (12 * c))
      atTop (𝓝 0) := by
  have heq : (fun m : ℝ => Q * (8 * c ^ 2 * R ^ 3 / m ^ 2) * Real.exp (12 * c)) =
      (fun m : ℝ => (Q * (8 * c ^ 2 * R ^ 3) * Real.exp (12 * c)) * (m⁻¹) ^ 2) := by
    funext m
    simp only [div_eq_mul_inv, inv_pow]
    ring
  rw [heq]
  simpa only [zero_pow (by decide : 2 ≠ 0), mul_zero] using
    ((tendsto_inv_atTop_zero : Tendsto (fun m : ℝ => m⁻¹) atTop (𝓝 0)).pow 2).const_mul
      (Q * (8 * c ^ 2 * R ^ 3) * Real.exp (12 * c))

theorem HasProfile.negative_eq {n : ℕ} (hn : 0 < n) {m : ℝ} (hm : 0 < m)
    {core F : Space (n + 1) → ℝ} {right : ℝ → Space n → ℝ}
    (hF : HasProfile m core right F) {z : ℝ} (hz : z ∈ Icc 0 (length m))
    {y : Space n} (hy : y ∈ closedBall (0 : Space n) (2 * Real.sqrt n)) :
    F (point n (-4 - z, y)) = -right z y := by
  have hx : point n (-4 - z, y) ∈ closure (domain n m) := by
    apply slab_point_mem_closure (by linarith [length_pos hm])
      (show -4 - z ∈ Icc (-4 - length m) (4 + length m) from
        ⟨by linarith [hz.2], by linarith [hz.1, length_pos hm]⟩)
    rwa [closure_ball (0 : Space n) (CoreMarginal.radius_pos hn).ne']
  have hodd := hF.odd _ hx
  rw [reflection_point, show -(-4 - z) = 4 + z by ring, hF.right_eq z hz y hy] at hodd
  linarith

theorem negative_profile_error_of_positive {n : ℕ} (hn : 0 < n) {m : ℝ} (hm : 0 < m)
    {core F : Space (n + 1) → ℝ} {right approx : ℝ → Space n → ℝ}
    (hF : HasProfile m core right F) {err : ℝ}
    (hpos : ∀ z ∈ Icc 0 (length m), ∀ y ∈ closedBall (0 : Space n) (2 * Real.sqrt n),
      |F (point n (4 + z, y)) - approx z y| ≤ err) :
    ∀ z ∈ Icc 0 (length m), ∀ y ∈ closedBall (0 : Space n) (2 * Real.sqrt n),
      abs (|F (point n (-4 - z, y))| - |approx z y|) ≤ err := by
  intro z hz y hy
  rw [hF.negative_eq hn hm hz hy, abs_neg]
  apply (abs_abs_sub_abs_le_abs_sub _ _).trans
  simpa only [hF.right_eq z hz y hy] using hpos z hz y hy

end HotSpots.Wing
