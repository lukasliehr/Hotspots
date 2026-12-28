import HotSpots.Core.Interval.IntervalBaselineGround
import HotSpots.Core.Interval.IntervalMixedLowerBound
import HotSpots.Core.Interval.ConstantDriftClassical

/-! The baseline is least among every nonzero classical mixed solution,
and its classical solution space is spanned by the explicit normalized phi. -/

noncomputable section
set_option autoImplicit false
open Set
open scoped ContDiff

namespace HotSpots.IntervalBaseline

open RealLine HotSpots.Interval

theorem phi_classical : ContDiffOn ℝ 2 phi (Icc 0 4) ∧ phi 0 = 0 ∧
    derivWithin phi (Icc 0 4) 4 = 0 ∧
    ∀ t ∈ Icc 0 4, -derivWithin (derivWithin phi (Icc 0 4)) (Icc 0 4) t +
      2 * derivWithin phi (Icc 0 4) t = eigenvalue * phi t := by
  have hF : ContDiff ℝ 2 phi := phi_smooth.of_le (by exact WithTop.coe_le_coe.mpr le_top)
  have hd := hF.differentiable (by norm_num)
  refine ⟨hF.contDiffOn, phi_left, ?_, ?_⟩
  · rw [ConstantDrift.global_derivWithin length_pos hd (by norm_num), phi_right_neumann]
  · intro t ht
    rw [ConstantDrift.global_second_derivWithin length_pos hF ht,
      ConstantDrift.global_derivWithin length_pos hd ht]
    exact phi_equation t

theorem mixed_classical_lower_bound {μ : ℝ} {f g : ℝ → ℝ}
    (c : ClassicalFlux 4 μ density f g) (hne : ∃ t ∈ Icc 0 4, c.value t ≠ 0)
    (h0 : c.value 0 = 0) (hEnd : c.flux 4 = 0) : eigenvalue ≤ μ := by
  rw [← mixedValue_eq]
  exact mixed_classical_eigenvalue_ge_ground length_pos density density_smooth density_pos c hne h0 hEnd

theorem mixed_classical_spanned {f g : ℝ → ℝ} (d : ClassicalFlux 4 eigenvalue density f g)
    (h0 : d.value 0 = 0) : ∃ r : ℝ, ∀ t ∈ Icc 0 4, d.value t = r * phi t := by
  let c := ConstantDrift.fluxOfGlobal 1 phi
    (phi_smooth.of_le (by exact WithTop.coe_le_coe.mpr le_top)) (A := 4) (μ := eigenvalue)
    (fun t _ => by simpa only [mul_one] using phi_equation t)
  obtain ⟨r, hr⟩ := c.proportional_mixed d density_smooth.continuousOn density_pos
    ⟨4, by norm_num, by change phi 4 ≠ 0; rw [phi_right]; norm_num⟩ phi_left h0
  exact ⟨r, fun t ht => (hr t ht).1⟩

theorem classical_mixed_min {μ : ℝ} (F : ℝ → ℝ) (hF : ContDiffOn ℝ 2 F (Icc 0 4))
    (hEq : ∀ t ∈ Icc 0 4,
      -derivWithin (derivWithin F (Icc 0 4)) (Icc 0 4) t +
        2 * derivWithin F (Icc 0 4) t = μ * F t)
    (hne : ∃ t ∈ Icc 0 4, F t ≠ 0) (h0 : F 0 = 0)
    (hEnd : derivWithin F (Icc 0 4) 4 = 0) : eigenvalue ≤ μ := by
  let c := ConstantDrift.fluxOfClassical length_pos 1 F hF
    (fun t ht => by simpa only [mul_one] using hEq t ht)
  exact mixed_classical_lower_bound c hne h0
    (by change density 4 * derivWithin F (Icc 0 4) 4 = 0; rw [hEnd, mul_zero])

theorem classical_mixed_spanned (F : ℝ → ℝ) (hF : ContDiffOn ℝ 2 F (Icc 0 4))
    (hEq : ∀ t ∈ Icc 0 4,
      -derivWithin (derivWithin F (Icc 0 4)) (Icc 0 4) t +
        2 * derivWithin F (Icc 0 4) t = eigenvalue * F t)
    (h0 : F 0 = 0) : ∃ r : ℝ, EqOn F (fun t => r * phi t) (Icc 0 4) := by
  let c := ConstantDrift.fluxOfClassical length_pos 1 F hF
    (fun t ht => by simpa only [mul_one] using hEq t ht)
  exact mixed_classical_spanned c h0

end HotSpots.IntervalBaseline
