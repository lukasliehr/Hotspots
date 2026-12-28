import HotSpots.Sobolev.Calculus.BoundedC1Chain
import HotSpots.Sobolev.Calculus.L2DominatedLimit
import HotSpots.Sobolev.Calculus.LevelSetRegularization

/-! The original weak gradient vanishes a.e. on each level set. The proof
uses bounded smooth chain rules, dominated L2 limits and gradient uniqueness. -/

noncomputable section
set_option autoImplicit false
open MeasureTheory Set Filter
open scoped Topology ContDiff NNReal

namespace HotSpots

variable {d : ℕ} {K : Set (Space d)}

theorem HasH1Gradient.zero_on_level (ho : IsOpen K) (hbounded : Bornology.IsBounded K)
    (hconvex : Convex ℝ K) (hne : K.Nonempty)
    {f : Space d → ℝ} {G : Space d → Space d} (hw : HasH1Gradient K f G) (c : ℝ) :
    ∀ᵐ x ∂volume.restrict K, f x = c → G x = 0 := by
  let : IsFiniteMeasure (volume.restrict K) :=
    ⟨by simpa using hbounded.measure_lt_top (μ := volume)⟩
  let u : ℕ → Space d → ℝ := fun n x => LevelSet.regularize c (LevelSet.scale n) (f x)
  let H : ℕ → Space d → Space d := fun n x =>
    LevelSet.coefficient c (LevelSet.scale n) (f x) • G x
  let V : Space d → Space d := fun x => (if f x = c then (1 : ℝ) else 0) • G x
  have hseq (n : ℕ) : HasH1Gradient K (u n) (H n) := by
    have h := hw.comp_bounded_c1 ho hbounded hconvex hne
      (LevelSet.regularize_smooth c (LevelSet.scale n))
      (C := (1 : ℝ≥0)) (LevelSet.regularize_deriv_norm_le c (LevelSet.scale_pos n))
    simpa only [Function.comp_def, LevelSet.regularize_deriv c (LevelSet.scale_pos n)] using h
  have hs := L2Composition.dominated_limit (μ := volume.restrict K)
    (u := u) (v := fun _ => (0 : ℝ)) (B := fun _ => Real.pi / 2)
    (fun n => (hseq n).1.1) (memLp_const _) ?_ ?_
  · have hg := L2Composition.dominated_limit (μ := volume.restrict K)
      (u := H) (v := V) (B := fun x => ‖G x‖)
      (fun n => (hseq n).2.1.1) hw.2.1.norm ?_ ?_
    · have hzero : HasH1Gradient K (fun _ => 0) V :=
        Sobolev.hasH1Gradient_of_integral_tendsto (l := atTop) hseq hs.1 hg.1 hs.2 hg.2
      filter_upwards [hzero.unique (HasH1Gradient.zero K) ho] with x hx
      intro hfx
      simpa only [V, if_pos hfx, one_smul] using hx
    · intro n
      filter_upwards [] with x
      change ‖LevelSet.coefficient c (LevelSet.scale n) (f x) • G x‖ ≤ ‖‖G x‖‖
      rw [norm_smul, Real.norm_eq_abs,
        abs_of_nonneg (LevelSet.coefficient_bounds c (LevelSet.scale_pos n) (f x)).1, norm_norm]
      exact (mul_le_mul_of_nonneg_right
        (LevelSet.coefficient_bounds c (LevelSet.scale_pos n) (f x)).2 (norm_nonneg _)).trans_eq (one_mul _)
    · exact Eventually.of_forall fun x => (LevelSet.coefficient_tendsto c (f x)).smul_const (G x)
  · intro n
    filter_upwards [] with x
    change ‖LevelSet.regularize c (LevelSet.scale n) (f x)‖ ≤ ‖Real.pi / 2‖
    have hpi : ‖Real.pi / 2‖ = Real.pi / 2 := by
      rw [Real.norm_eq_abs, abs_of_pos (div_pos Real.pi_pos (by norm_num : (0 : ℝ) < 2))]
    rw [hpi]
    exact (LevelSet.regularize_norm_le c (LevelSet.scale_pos n) (f x)).trans
      ((mul_le_mul_of_nonneg_right (LevelSet.scale_le_one n) (by positivity)).trans_eq (one_mul _))
  · exact Eventually.of_forall fun x => LevelSet.regularize_tendsto c (f x)

namespace WeightedSobolev

theorem HasWeightedH1Gradient.zero_on_level (W : Weight K) (ho : IsOpen K)
    (hbounded : Bornology.IsBounded K) (hconvex : Convex ℝ K) (hne : K.Nonempty)
    {f : Space d → ℝ} {G : Space d → Space d} (hw : HasWeightedH1Gradient W f G) (c : ℝ) :
    ∀ᵐ x ∂W.measure, f x = c → G x = 0 :=
  W.ae_iff.mpr (((hasWeightedH1Gradient_iff W).mp hw).zero_on_level ho hbounded hconvex hne c)

end WeightedSobolev
end HotSpots
