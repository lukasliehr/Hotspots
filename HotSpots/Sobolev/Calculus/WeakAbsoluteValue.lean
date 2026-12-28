import HotSpots.Sobolev.Calculus.AbsoluteValueRegularization
import HotSpots.Sobolev.Calculus.WeakGradientLevelSet

/-! Absolute values of arbitrary weak pairs belong to the original graph,
with sign times the original gradient. -/

noncomputable section
set_option autoImplicit false
open MeasureTheory Set Filter
open scoped Topology NNReal

namespace HotSpots

variable {d : ℕ} {K : Set (Space d)}

theorem HasH1Gradient.abs (ho : IsOpen K) (hbounded : Bornology.IsBounded K)
    (hconvex : Convex ℝ K) (hne : K.Nonempty)
    {f : Space d → ℝ} {G : Space d → Space d} (hw : HasH1Gradient K f G) :
    HasH1Gradient K (fun x => |f x|) (fun x => AbsoluteValue.signum (f x) • G x) := by
  let : IsFiniteMeasure (volume.restrict K) :=
    ⟨by simpa using hbounded.measure_lt_top (μ := volume)⟩
  let u : ℕ → Space d → ℝ := fun n x => AbsoluteValue.regularize (LevelSet.scale n) (f x)
  let H : ℕ → Space d → Space d := fun n x => AbsoluteValue.coefficient (LevelSet.scale n) (f x) • G x
  have hseq n : HasH1Gradient K (u n) (H n) := by
    have h := hw.comp_bounded_c1 ho hbounded hconvex hne
      (AbsoluteValue.regularize_smooth (LevelSet.scale_pos n))
      (C := (1 : ℝ≥0)) (AbsoluteValue.regularize_deriv_norm_le (LevelSet.scale_pos n))
    simpa only [Function.comp_def, AbsoluteValue.regularize_deriv (LevelSet.scale_pos n)] using h
  have hB : MemLp (fun x => |f x| + 1) 2 (volume.restrict K) := by
    have h := hw.1.norm.add (memLp_const (1 : ℝ))
    change MemLp (fun x => ‖f x‖ + 1) 2 (volume.restrict K) at h
    simpa only [Real.norm_eq_abs] using h
  have hs := L2Composition.dominated_limit (μ := volume.restrict K)
    (u := u) (v := fun x => |f x|) (B := fun x => |f x| + 1)
    (fun n => (hseq n).1.1) hB ?_ ?_
  · have hg := L2Composition.dominated_limit (μ := volume.restrict K)
      (u := H) (v := fun x => AbsoluteValue.signum (f x) • G x) (B := fun x => ‖G x‖)
      (fun n => (hseq n).2.1.1) hw.2.1.norm ?_ ?_
    · exact Sobolev.hasH1Gradient_of_integral_tendsto (l := atTop) hseq hs.1 hg.1 hs.2 hg.2
    · intro n
      filter_upwards [] with x
      change ‖AbsoluteValue.coefficient (LevelSet.scale n) (f x) • G x‖ ≤ ‖‖G x‖‖
      rw [norm_smul, norm_norm]
      exact (mul_le_mul_of_nonneg_right
        (AbsoluteValue.coefficient_norm_le (LevelSet.scale_pos n) (f x)) (norm_nonneg _)).trans_eq (one_mul _)
    · exact Eventually.of_forall fun x => (AbsoluteValue.coefficient_tendsto (f x)).smul_const (G x)
  · intro n
    filter_upwards [] with x
    change ‖AbsoluteValue.regularize (LevelSet.scale n) (f x)‖ ≤ ‖|f x| + 1‖
    rw [Real.norm_eq_abs, abs_of_pos (AbsoluteValue.regularize_pos (LevelSet.scale_pos n) (f x))]
    have hBnorm : ‖|f x| + 1‖ = |f x| + 1 := by
      rw [Real.norm_eq_abs, abs_of_nonneg (by positivity)]
    rw [hBnorm]
    exact (AbsoluteValue.regularize_bounds (LevelSet.scale_pos n) (f x)).2.trans
      (add_le_add le_rfl (LevelSet.scale_le_one n))
  · exact Eventually.of_forall fun x => AbsoluteValue.regularize_tendsto (f x)

theorem HasH1Gradient.abs_gradient_norm (ho : IsOpen K) (hbounded : Bornology.IsBounded K)
    (hconvex : Convex ℝ K) (hne : K.Nonempty)
    {f : Space d → ℝ} {G : Space d → Space d} (hw : HasH1Gradient K f G) :
    ∀ᵐ x ∂volume.restrict K, ‖AbsoluteValue.signum (f x) • G x‖ = ‖G x‖ := by
  filter_upwards [hw.zero_on_level ho hbounded hconvex hne 0] with x hx
  rcases lt_trichotomy (f x) 0 with hfx | hfx | hfx
  · rw [AbsoluteValue.signum_neg hfx, neg_one_smul, norm_neg]
  · rw [hx hfx, smul_zero]
  · rw [AbsoluteValue.signum_pos hfx, one_smul]

namespace WeightedSobolev

theorem HasWeightedH1Gradient.abs (W : Weight K) (ho : IsOpen K)
    (hbounded : Bornology.IsBounded K) (hconvex : Convex ℝ K) (hne : K.Nonempty)
    {f : Space d → ℝ} {G : Space d → Space d} (hw : HasWeightedH1Gradient W f G) :
    HasWeightedH1Gradient W (fun x => |f x|) (fun x => AbsoluteValue.signum (f x) • G x) :=
  (hasWeightedH1Gradient_iff W).mpr (((hasWeightedH1Gradient_iff W).mp hw).abs ho hbounded hconvex hne)

end WeightedSobolev
end HotSpots
