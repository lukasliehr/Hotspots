import HotSpots.Core.Interval.IntervalClassicalConverse

/-! Absolute values of classical interval functions belong to the same weak
Sobolev space and preserve the squared derivative almost everywhere. -/

noncomputable section
set_option autoImplicit false
open MeasureTheory Set Filter
open scoped Topology ContDiff

namespace HotSpots.RealLine

theorem norm_deriv_abs_of_differentiable {f : ℝ → ℝ} {g t : ℝ}
    (hf : HasDerivAt f g t) (ha : DifferentiableAt ℝ (fun x => |f x|) t) :
    ‖deriv (fun x => |f x|) t‖ = ‖g‖ := by
  rcases lt_trichotomy (f t) 0 with hn | hz | hp
  · have hd : HasDerivAt (fun x => |f x|) (-1 * g) t := (hasDerivAt_abs_neg hn).comp t hf
    rw [hd.deriv]
    simp
  · have hmin : IsLocalMin (fun x => |f x|) t := by
      apply Eventually.of_forall
      intro x
      simpa only [hz, abs_zero] using abs_nonneg (f x)
    have hminAdd : IsLocalMin (fun x => |f x| + f x) t := by
      apply Eventually.of_forall
      intro x
      simp only [hz, abs_zero, zero_add]
      have h := neg_le_abs (f x)
      linarith
    have ha0 := hmin.deriv_eq_zero
    have hg0 := hminAdd.hasDerivAt_eq_zero (ha.hasDerivAt.add hf)
    have hg : g = 0 := by linarith
    rw [ha0, hg]
  · have hd : HasDerivAt (fun x => |f x|) (1 * g) t := (hasDerivAt_abs_pos hp).comp t hf
    rw [hd.deriv]
    simp

theorem abs_ac_of_contDiffOn {A : ℝ} (hA : 0 ≤ A) {f : ℝ → ℝ}
    (hf : ContDiffOn ℝ 1 f (Icc 0 A)) :
    AbsolutelyContinuousOnInterval (fun t => |f t|) 0 A := by
  obtain ⟨K, hK⟩ := hf.exists_lipschitzOnWith (by norm_num) (convex_Icc 0 A) isCompact_Icc
  have hnorm := lipschitzWith_one_norm.comp_lipschitzOnWith hK
  apply LipschitzOnWith.absolutelyContinuousOnInterval
  simpa only [uIcc_of_le hA, Function.comp_def, Real.norm_eq_abs, one_mul] using hnorm

theorem abs_weak_derivative {A : ℝ} (hA : 0 ≤ A) {f g : ℝ → ℝ}
    (hf : ContDiffOn ℝ 1 f (Icc 0 A))
    (hg : MemLp g 2 (volume.restrict (Ioo 0 A)))
    (hd : ∀ᵐ t ∂volume.restrict (Ioo 0 A), HasDerivAt f (g t) t) :
    HasWeakDerivative (Ioo 0 A) (fun t => |f t|) (deriv (fun t => |f t|)) ∧
      (∀ᵐ t ∂volume.restrict (Ioo 0 A), (deriv (fun t => |f t|) t) ^ 2 = (g t) ^ 2) := by
  have hac := abs_ac_of_contDiffOn hA hf
  have heq : ∀ᵐ t ∂volume.restrict (Ioo 0 A),
      ‖deriv (fun t => |f t|) t‖ = ‖g t‖ := by
    filter_upwards [hd, ae_restrict_of_ae hac.ae_differentiableAt,
      ae_restrict_mem measurableSet_Ioo] with t ht ha htI
    apply norm_deriv_abs_of_differentiable ht
    exact ha (by simpa only [uIcc_of_le hA] using Ioo_subset_Icc_self htI)
  have hga := hg.congr_norm (aestronglyMeasurable_deriv (fun t => |f t|) _)
    (heq.mono fun _ ht => ht.symm)
  refine ⟨weakDerivative_of_ac_deriv hA hac
    (continuous_memLp_interval hf.continuousOn.abs) hga, ?_⟩
  filter_upwards [heq] with t ht
  change |deriv (fun t => |f t|) t| = |g t| at ht
  exact (sq_abs _).symm.trans ((congrArg (fun z : ℝ => z ^ 2) ht).trans (sq_abs _))

end HotSpots.RealLine
