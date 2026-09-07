import HotSpots.Foundations.SmoothGradient

/-! Basic spectral identities for the original unrestricted weak predicate.
Blueprint: `lem:weak-eigen-identities`.
-/

noncomputable section
set_option autoImplicit false
open MeasureTheory Set

namespace HotSpots.IsNeumannEigenfunction

variable {d : ℕ} {K : Set (Space d)} {μ ν : ℝ} {u v : Space d → ℝ}

theorem eigenvalue_nonneg (hu : IsNeumannEigenfunction K μ u) : 0 ≤ μ := by
  obtain ⟨hpos, Du, hDu, hweak⟩ := hu
  have heq := hweak u Du hDu
  have henergy : 0 ≤ ∫ x in K, inner ℝ (Du x) (Du x) :=
    integral_nonneg fun _ => real_inner_self_nonneg
  simp only [← pow_two] at heq
  nlinarith

theorem integral_eq_zero [IsFiniteMeasure (volume.restrict K)]
    (hu : IsNeumannEigenfunction K μ u) (hμ : μ ≠ 0) : (∫ x in K, u x) = 0 := by
  obtain ⟨_, Du, _, hweak⟩ := hu
  have h := hweak (fun _ => 1) (fun _ => 0) (hasH1Gradient_const K 1)
  simp only [inner_zero_right, integral_zero, mul_one] at h
  exact (mul_eq_zero.mp h.symm).resolve_left hμ

theorem orthogonal (hu : IsNeumannEigenfunction K μ u)
    (hv : IsNeumannEigenfunction K ν v) (hne : μ ≠ ν) :
    (∫ x in K, u x * v x) = 0 := by
  obtain ⟨_, Du, hDu, hwu⟩ := hu
  obtain ⟨_, Dv, hDv, hwv⟩ := hv
  have heq : μ * (∫ x in K, u x * v x) = ν * (∫ x in K, u x * v x) := by
    calc
      _ = ∫ x in K, inner ℝ (Du x) (Dv x) := (hwu v Dv hDv).symm
      _ = ∫ x in K, inner ℝ (Dv x) (Du x) := by
        apply integral_congr_ae
        exact Filter.Eventually.of_forall fun _ => real_inner_comm _ _
      _ = ν * (∫ x in K, v x * u x) := hwv u Du hDu
      _ = _ := by simp only [mul_comm]
  have hz : (μ - ν) * (∫ x in K, u x * v x) = 0 := by nlinarith [heq]
  exact (mul_eq_zero.mp hz).resolve_left (sub_ne_zero.mpr hne)

end HotSpots.IsNeumannEigenfunction
