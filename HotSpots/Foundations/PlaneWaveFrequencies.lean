import HotSpots.Foundations.PlaneWaveIndependence

/-! Infinitely many distinct frequencies on a positive-radius sphere in
at least two dimensions, using the first two coordinate axes. -/
noncomputable section
set_option autoImplicit false
open Set

namespace HotSpots.PlaneWave
variable {d : ℕ} (hd : 2 ≤ d) (R : ℝ)

def frequency (t : ℝ) : Space d :=
  (R / Real.sqrt (1 + t ^ 2)) • EuclideanSpace.single ⟨0, by omega⟩ 1 +
    (R / Real.sqrt (1 + t ^ 2) * t) • EuclideanSpace.single ⟨1, by omega⟩ 1

theorem frequency_first (t : ℝ) :
    frequency hd R t ⟨0, by omega⟩ = R / Real.sqrt (1 + t ^ 2) := by
  simp [frequency, EuclideanSpace.single_apply, PiLp.add_apply, PiLp.smul_apply]

theorem frequency_second (t : ℝ) :
    frequency hd R t ⟨1, by omega⟩ = R / Real.sqrt (1 + t ^ 2) * t := by
  simp [frequency, EuclideanSpace.single_apply, PiLp.add_apply, PiLp.smul_apply]

theorem frequency_norm_sq (t : ℝ) : ‖frequency hd R t‖ ^ 2 = R ^ 2 := by
  let i : Fin d := ⟨0, by omega⟩
  let j : Fin d := ⟨1, by omega⟩
  have hij : i ≠ j := by simp [i, j, Fin.ext_iff]
  have hji : j ≠ i := Ne.symm hij
  have he : inner ℝ (EuclideanSpace.single i (1 : ℝ)) (EuclideanSpace.single j (1 : ℝ)) = 0 := by
    simp [EuclideanSpace.inner_single_left, EuclideanSpace.single_apply, hij, hji]
  have hae : inner ℝ (EuclideanSpace.single i (1 : ℝ)) (EuclideanSpace.single i (1 : ℝ)) = 1 := by simp
  have hbe : inner ℝ (EuclideanSpace.single j (1 : ℝ)) (EuclideanSpace.single j (1 : ℝ)) = 1 := by simp
  have he' : inner ℝ (EuclideanSpace.single j (1 : ℝ)) (EuclideanSpace.single i (1 : ℝ)) = 0 :=
    (real_inner_comm _ _).trans he
  calc
    _ = (R / Real.sqrt (1 + t ^ 2)) ^ 2 + (R / Real.sqrt (1 + t ^ 2) * t) ^ 2 := by
      rw [← real_inner_self_eq_norm_sq]
      change inner ℝ ((R / Real.sqrt (1 + t ^ 2)) • EuclideanSpace.single i (1 : ℝ) +
        (R / Real.sqrt (1 + t ^ 2) * t) • EuclideanSpace.single j (1 : ℝ))
        ((R / Real.sqrt (1 + t ^ 2)) • EuclideanSpace.single i (1 : ℝ) +
        (R / Real.sqrt (1 + t ^ 2) * t) • EuclideanSpace.single j (1 : ℝ)) = _
      simp only [inner_add_left, inner_add_right, real_inner_smul_left, real_inner_smul_right,
        he, he', hae, hbe]
      ring
    _ = (R / Real.sqrt (1 + t ^ 2)) ^ 2 * (1 + t ^ 2) := by ring
    _ = R ^ 2 := by
      rw [div_pow, Real.sq_sqrt (by positivity)]
      exact div_mul_cancel₀ _ (by positivity)

theorem frequency_injective (hR : 0 < R) : Function.Injective (frequency hd R) := by
  intro t s h
  have h0 := congrArg (fun x : Space d => x ⟨0, by omega⟩) h
  have h1 := congrArg (fun x : Space d => x ⟨1, by omega⟩) h
  simp only [frequency_first] at h0
  simp only [frequency_second] at h1
  rw [h0] at h1
  exact (mul_left_cancel₀ (ne_of_gt (div_pos hR (Real.sqrt_pos.mpr (by positivity)))) h1)

include hd in
theorem exists_injective_frequencies (hR : 0 < R) :
    ∃ ξ : ℕ → Space d, Function.Injective ξ ∧ ∀ j, ‖ξ j‖ ^ 2 = R ^ 2 := by
  refine ⟨fun j => frequency hd R (j : ℝ), ?_, fun j => frequency_norm_sq hd R j⟩
  exact (frequency_injective hd R hR).comp Nat.cast_injective

end HotSpots.PlaneWave
