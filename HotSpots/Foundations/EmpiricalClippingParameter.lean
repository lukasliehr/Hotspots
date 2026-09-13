import HotSpots.Foundations.ClippingParameter
import HotSpots.Foundations.EmpiricalGradientBounds
import HotSpots.Foundations.DetectorUniformSmoothBounds

/-! The empirical detector has a dimension independent clipping-parameter modulus. -/
noncomputable section
set_option autoImplicit false
open Set Metric
open scoped NNReal ContDiff
namespace HotSpots.Empirical

theorem average_lipschitz {n : ℕ} (hn : 0 < n) {ψ : ℝ → ℝ}
    (hψ : ContDiff ℝ 1 ψ) {D : ℝ} (hD : 0 ≤ D) (hb : ∀ r, |deriv ψ r| ≤ D) :
    LipschitzWith ⟨D / Real.sqrt n, div_nonneg hD (Real.sqrt_nonneg _)⟩ (average (n := n) ψ) := by
  apply lipschitzWith_of_nnnorm_fderiv_le ((average_contDiff hψ).differentiable (by simp))
  intro y
  have he : ‖gradient (average ψ) y‖ = ‖fderiv ℝ (average ψ) y‖ :=
    (InnerProductSpace.toDual ℝ (Space n)).symm.norm_map _
  exact_mod_cast he ▸ gradient_bound hn (fun i => hψ.differentiable (by simp) _) hD (fun _ => hb _)

theorem clipped_parameter_bound {n : ℕ} (hn : 0 < n) {ψ : ℝ → ℝ}
    (hψ : ContDiff ℝ 1 ψ) {D : ℝ} (hD : 0 ≤ D) (hb : ∀ r, |deriv ψ r| ≤ D)
    (a b : ℝ) {y : Space n} (hy : ‖y‖ ≤ 2 * Real.sqrt n) :
    |average ψ (Clipping.vector a y) - average ψ (Clipping.vector b y)| ≤ 2 * D * |a - b| := by
  have hs : 0 < Real.sqrt (n : ℝ) := Real.sqrt_pos.mpr (Nat.cast_pos.mpr hn)
  have h := (average_lipschitz hn hψ hD hb).dist_le_mul (Clipping.vector a y) (Clipping.vector b y)
  rw [Real.dist_eq, dist_eq_norm] at h
  calc
    _ ≤ (D / Real.sqrt n) * ‖Clipping.vector a y - Clipping.vector b y‖ := h
    _ ≤ (D / Real.sqrt n) * (|a - b| * ‖y‖) :=
      mul_le_mul_of_nonneg_left (Clipping.vector_parameter_bound a b y) (div_nonneg hD hs.le)
    _ ≤ (D / Real.sqrt n) * (|a - b| * (2 * Real.sqrt n)) := by gcongr
    _ = _ := by field_simp

end HotSpots.Empirical

namespace HotSpots.Detector

theorem test_derivative_bound (astar : ℝ) {δ : ℝ} (hδ : 0 < δ) :
    ∃ D : ℝ, 0 < D ∧ ∀ r, |deriv (testFunction astar δ hδ) r| ≤ D := by
  obtain ⟨C, D, E, hC, hD, hE, hb⟩ := clipped_two_derivative_bounds astar hδ
  obtain ⟨hφ, hf, hd, he⟩ := hb 1 (by constructor <;> norm_num)
  have hfun : clipped astar δ hδ 1 = testFunction astar δ hδ := by
    ext r
    simp [clipped, Clipping.scalar]
  exact ⟨D, hD, by simpa only [hfun] using hd⟩

theorem finite_parameter_cover {astar ε : ℝ} (hε : 0 < ε) :
    ∃ s : Finset ℝ, (∀ a ∈ s, a ∈ Icc astar (3 / 4 : ℝ)) ∧
      ∀ a ∈ Icc astar (3 / 4 : ℝ), ∃ b ∈ s, |a - b| < ε := by
  classical
  obtain ⟨s, hs, hfin, hcover⟩ := (isCompact_Icc : IsCompact (Icc astar (3 / 4 : ℝ))).elim_finite_subcover_image
    (b := Icc astar (3 / 4 : ℝ)) (c := fun a => ball a ε) (fun _ _ => isOpen_ball)
    (fun a ha => mem_iUnion.mpr ⟨a, mem_iUnion.mpr ⟨ha, mem_ball_self hε⟩⟩)
  refine ⟨hfin.toFinset, ?_, ?_⟩
  · intro a ha
    exact hs (hfin.mem_toFinset.mp ha)
  · intro a ha
    obtain ⟨b, hb, hab⟩ := mem_iUnion₂.mp (hcover ha)
    exact ⟨b, hfin.mem_toFinset.mpr hb, by simpa only [mem_ball, Real.dist_eq] using hab⟩

end HotSpots.Detector
