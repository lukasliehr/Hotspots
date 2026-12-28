import HotSpots.Core.Interval.ConstantDriftNeumann

/-! Closed-interval C2 constant-drift equations use their unique within
derivatives at both endpoints and yield the constructed weighted flux. -/

noncomputable section
set_option autoImplicit false
open Set
open scoped ContDiff

namespace HotSpots.ConstantDrift

open RealLine

theorem global_derivWithin {A : ℝ} (hA : 0 < A) {F : ℝ → ℝ}
    (hF : Differentiable ℝ F) {t : ℝ} (ht : t ∈ Icc 0 A) :
    derivWithin F (Icc 0 A) t = deriv F t :=
  (hF t).hasDerivAt.hasDerivWithinAt.derivWithin
    ((uniqueDiffOn_Icc hA).uniqueDiffWithinAt ht)

theorem global_second_derivWithin {A : ℝ} (hA : 0 < A) {F : ℝ → ℝ}
    (hF : ContDiff ℝ 2 F) {t : ℝ} (ht : t ∈ Icc 0 A) :
    derivWithin (derivWithin F (Icc 0 A)) (Icc 0 A) t = deriv (deriv F) t := by
  have he := fun s hs => global_derivWithin hA (hF.differentiable (by norm_num)) (t := s) hs
  have hd : HasDerivWithinAt (derivWithin F (Icc 0 A)) (deriv (deriv F) t) (Icc 0 A) t :=
    (hF.differentiable_deriv_two t).hasDerivAt.hasDerivWithinAt.congr he (he t ht)
  exact hd.derivWithin ((uniqueDiffOn_Icc hA).uniqueDiffWithinAt ht)

def fluxOfClassical {A μ : ℝ} (hA : 0 < A) (c : ℝ) (F : ℝ → ℝ)
    (hF : ContDiffOn ℝ 2 F (Icc 0 A))
    (hEq : ∀ t ∈ Icc 0 A,
      -derivWithin (derivWithin F (Icc 0 A)) (Icc 0 A) t +
        2 * c * derivWithin F (Icc 0 A) t = μ * F t) :
    ClassicalFlux A μ (weight c) F (derivWithin F (Icc 0 A)) := by
  apply HotSpots.Interval.classicalFluxOfEquation hA (weight c) F
    ((weight_smooth c).of_le (by simp) : ContDiff ℝ 1 (weight c)).contDiffOn
    (fun t _ => weight_pos c t) hF
  intro t ht
  have hG : ContDiffOn ℝ 1 (derivWithin F (Icc 0 A)) (Icc 0 A) :=
    hF.derivWithin (uniqueDiffOn_Icc hA) (by norm_num)
  have hd := ((weight_hasDerivAt c t).hasDerivWithinAt (s := Icc 0 A)).mul
    (((hG.differentiableOn (by norm_num)) t ht).hasDerivWithinAt)
  convert hd using 1 <;> first | rfl | nlinarith [congrArg (fun z => weight c t * z) (hEq t ht)]

theorem positive_classical_neumann {A a μ : ℝ} (hA : 0 < A) (ha : 0 < a) (hμ : 0 < μ)
    (F : ℝ → ℝ) (hF : ContDiffOn ℝ 2 F (Icc 0 A))
    (hEq : ∀ t ∈ Icc 0 A,
      -derivWithin (derivWithin F (Icc 0 A)) (Icc 0 A) t +
        a * derivWithin F (Icc 0 A) t = μ * F t)
    (hne : ∃ t ∈ Icc 0 A, F t ≠ 0)
    (h0 : derivWithin F (Icc 0 A) 0 = 0) (hEnd : derivWithin F (Icc 0 A) A = 0) :
    ∃ j : ℕ, 0 < j ∧ μ = a ^ 2 / 4 + ((j : ℝ) * Real.pi / A) ^ 2 := by
  have heq : 2 * (a / 2) = a := by ring
  let c := fluxOfClassical hA (a / 2) F hF (μ := μ)
    (fun t ht => by rw [heq]; exact hEq t ht)
  obtain ⟨j, hj, he⟩ := positive_neumann_classification hA (div_pos ha (by norm_num)) hμ c hne
    (by change weight (a / 2) 0 * derivWithin F (Icc 0 A) 0 = 0; rw [h0, mul_zero])
    (by change weight (a / 2) A * derivWithin F (Icc 0 A) A = 0; rw [hEnd, mul_zero])
  refine ⟨j, hj, ?_⟩
  convert he using 1
  ring

theorem classical_neumann_modes {A a : ℝ} (hA : 0 < A) (j : ℕ) (hj : 0 < j) :
    ∃ F : ℝ → ℝ, ContDiff ℝ ∞ F ∧ F 0 = 1 ∧ deriv F 0 = 0 ∧ deriv F A = 0 ∧
      ∀ t : ℝ, -deriv (deriv F) t + a * deriv F t =
        (a ^ 2 / 4 + ((j : ℝ) * Real.pi / A) ^ 2) * F t := by
  obtain ⟨F, hF, hF0, hd0, hdA, he⟩ := neumann_mode_exists (c := a / 2) hA j hj
  refine ⟨F, hF, hF0, hd0, hdA, fun t => ?_⟩
  have h := he t
  convert h using 1 <;> ring

theorem classical_neumann_spectrum_iff {A a μ : ℝ} (hA : 0 < A) (ha : 0 < a) (hμ : 0 < μ) :
    (∃ F : ℝ → ℝ, ContDiffOn ℝ 2 F (Icc 0 A) ∧ (∃ t ∈ Icc 0 A, F t ≠ 0) ∧
      derivWithin F (Icc 0 A) 0 = 0 ∧ derivWithin F (Icc 0 A) A = 0 ∧
      ∀ t ∈ Icc 0 A, -derivWithin (derivWithin F (Icc 0 A)) (Icc 0 A) t +
        a * derivWithin F (Icc 0 A) t = μ * F t) ↔
    ∃ j : ℕ, 0 < j ∧ μ = a ^ 2 / 4 + ((j : ℝ) * Real.pi / A) ^ 2 := by
  constructor
  · rintro ⟨F, hF, hne, h0, hEnd, hEq⟩
    exact positive_classical_neumann hA ha hμ F hF hEq hne h0 hEnd
  · rintro ⟨j, hj, rfl⟩
    obtain ⟨F, hF, hF0, hd0, hdA, he⟩ := classical_neumann_modes (a := a) hA j hj
    have hF2 : ContDiff ℝ 2 F := hF.of_le (by exact WithTop.coe_le_coe.mpr le_top)
    have hFd := hF2.differentiable (by norm_num)
    refine ⟨F, hF2.contDiffOn, ⟨0, ⟨le_rfl, hA.le⟩, by rw [hF0]; norm_num⟩, ?_, ?_, ?_⟩
    · rw [global_derivWithin hA hFd ⟨le_rfl, hA.le⟩, hd0]
    · rw [global_derivWithin hA hFd ⟨hA.le, le_rfl⟩, hdA]
    · intro t ht
      rw [global_second_derivWithin hA hF2 ht, global_derivWithin hA hFd ht]
      exact he t

theorem classical_neumann_zero {A a : ℝ} (hA : 0 < A)
    (F : ℝ → ℝ) (hF : ContDiffOn ℝ 2 F (Icc 0 A))
    (hEq : ∀ t ∈ Icc 0 A,
      -derivWithin (derivWithin F (Icc 0 A)) (Icc 0 A) t +
        a * derivWithin F (Icc 0 A) t = 0)
    (h0 : derivWithin F (Icc 0 A) 0 = 0) : EqOn F (fun _ => F 0) (Icc 0 A) := by
  have heq : 2 * (a / 2) = a := by ring
  let c := fluxOfClassical hA (a / 2) F hF (μ := 0)
    (fun t ht => by rw [heq, zero_mul]; exact hEq t ht)
  exact neumann_zero_constant hA c
    (by change weight (a / 2) 0 * derivWithin F (Icc 0 A) 0 = 0; rw [h0, mul_zero])

end HotSpots.ConstantDrift
