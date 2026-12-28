import HotSpots.Barrel.RadialSpectrum.BarrelRadialLimit

/-! The endpoint-anchored radial estimate and its exact outer trace bound.
Only local absolute continuity and finite weighted energy are required. -/
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 800000
open MeasureTheory Set Filter
open scoped Topology ContDiff

namespace HotSpots.Barrel

theorem radial_anchored_trace_bound {p : ℕ} (hp : 0 < p) {f g : ℝ → ℝ}
    (hac : ∀ a ∈ Ioo (0 : ℝ) 1, AbsolutelyContinuousOnInterval f a 1)
    (hd : ∀ a ∈ Ioo (0 : ℝ) 1, deriv f =ᵐ[volume.restrict (Ioo a 1)] g)
    (hf : MemLp f 2 (beta p)) (hg : MemLp (fun s => s * g s) 2 (beta p)) :
    (∫ s, (f s - f 1) ^ 2 ∂beta p) ≤
      (4 / (p : ℝ) ^ 2) * ∫ s, s ^ 2 * g s ^ 2 ∂beta p ∧
    f 1 ^ 2 ≤ 2 * (∫ s, f s ^ 2 ∂beta p) +
      (8 / (p : ℝ) ^ 2) * ∫ s, s ^ 2 * g s ^ 2 ∂beta p := by
  let : NeZero p := ⟨hp.ne'⟩
  have hsub : MemLp (fun s => f s - f 1) 2 (beta p) := hf.sub (memLp_const (f 1))
  have hgap : (∫ s, (f s - f 1) ^ 2 ∂beta p) ≤
      (4 / (p : ℝ) ^ 2) * ∫ s, s ^ 2 * g s ^ 2 ∂beta p := by
    apply radial_anchored_bound hp (g := g)
    · intro a ha
      exact (hac a ha).fun_sub
        (contDiff_const : ContDiff ℝ 1 (fun _ : ℝ => f 1)).contDiffOn.absolutelyContinuousOnInterval
    · exact sub_self _
    · intro a ha
      simpa only [deriv_sub_const_fun] using hd a ha
    · exact hsub
    · exact hg
  refine ⟨hgap, ?_⟩
  have hint : (∫ s, (f 1) ^ 2 ∂beta p) ≤
      ∫ s, 2 * f s ^ 2 + 2 * (f s - f 1) ^ 2 ∂beta p := by
    apply integral_mono (integrable_const _)
      ((hf.integrable_sq.const_mul 2).add (hsub.integrable_sq.const_mul 2))
    intro s
    change f 1 ^ 2 ≤ 2 * f s ^ 2 + 2 * (f s - f 1) ^ 2
    nlinarith [sq_nonneg (f s + (f s - f 1))]
  have hsum : (∫ s, 2 * f s ^ 2 + 2 * (f s - f 1) ^ 2 ∂beta p) =
      2 * (∫ s, f s ^ 2 ∂beta p) + 2 * (∫ s, (f s - f 1) ^ 2 ∂beta p) := by
    simpa only [integral_const_mul] using!
      (integral_add (f := fun s => 2 * f s ^ 2) (g := fun s => 2 * (f s - f 1) ^ 2)
        (hf.integrable_sq.const_mul 2) (hsub.integrable_sq.const_mul 2))
  rw [hsum] at hint
  simp only [integral_const, measureReal_def, measure_univ, ENNReal.toReal_one, one_smul] at hint
  calc
    f 1 ^ 2 ≤ 2 * (∫ s, f s ^ 2 ∂beta p) +
        2 * (∫ s, (f s - f 1) ^ 2 ∂beta p) := hint
    _ ≤ 2 * (∫ s, f s ^ 2 ∂beta p) +
        2 * ((4 / (p : ℝ) ^ 2) * ∫ s, s ^ 2 * g s ^ 2 ∂beta p) :=
      add_le_add le_rfl (mul_le_mul_of_nonneg_left hgap (show (0 : ℝ) ≤ 2 by norm_num))
    _ = _ := by ring

theorem radial_anchored_trace_of_integrable_energy {p : ℕ} (hp : 0 < p) {f : ℝ → ℝ}
    (hac : ∀ a ∈ Ioo (0 : ℝ) 1, AbsolutelyContinuousOnInterval f a 1)
    (hf : MemLp f 2 (beta p))
    (henergy : Integrable (fun s => s ^ 2 * |deriv f s| ^ 2) (beta p)) :
    (∫ s, |f s - f 1| ^ 2 ∂beta p) ≤
      (4 / (p : ℝ) ^ 2) * ∫ s, s ^ 2 * |deriv f s| ^ 2 ∂beta p ∧
    |f 1| ^ 2 ≤ 2 * (∫ s, |f s| ^ 2 ∂beta p) +
      (8 / (p : ℝ) ^ 2) * ∫ s, s ^ 2 * |deriv f s| ^ 2 ∂beta p := by
  have hm : AEStronglyMeasurable (fun s => s * deriv f s) (beta p) :=
    measurable_id.aestronglyMeasurable.mul (aestronglyMeasurable_deriv f (beta p))
  have hg : MemLp (fun s => s * deriv f s) 2 (beta p) := by
    apply (memLp_two_iff_integrable_sq hm).mpr
    simpa only [mul_pow, sq_abs] using henergy
  simpa only [sq_abs] using
    radial_anchored_trace_bound hp hac (fun _ _ => EventuallyEq.rfl) hf hg

end HotSpots.Barrel
