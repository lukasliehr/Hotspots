import HotSpots.Core.Interval.IntervalWeight

/-! Upgrading an absolutely continuous primitive with a continuous derivative
to classical differentiability, including both endpoints in the within sense.
-/

noncomputable section
set_option autoImplicit false
open MeasureTheory Set Filter
open scoped Topology ContDiff

namespace HotSpots.RealLine

theorem ac_hasDerivWithinAt_of_continuous {A : ℝ} (hA : 0 < A) {f g : ℝ → ℝ}
    (hf : AbsolutelyContinuousOnInterval f 0 A) (hg : ContinuousOn g (Icc 0 A))
    (hd : deriv f =ᵐ[volume.restrict (Ioo 0 A)] g)
    {x : ℝ} (hx : x ∈ Icc 0 A) : HasDerivWithinAt f (g x) (Icc 0 A) x := by
  let P : ℝ → ℝ := fun y => f 0 + ∫ t in (0 : ℝ)..y, g t
  have heq : EqOn f P (Icc 0 A) := by
    intro y hy
    have hi := ac_sub_eq_integral hA.le hf hd ⟨le_rfl, hA.le⟩ hy hy.1
    rw [← intervalIntegral_eq_setIntegral hy.1] at hi
    dsimp only [P]
    linarith
  have : Fact (x ∈ Icc 0 A) := ⟨hx⟩
  have hP : HasDerivWithinAt P (g x) (Icc 0 A) x := by
    apply HasDerivWithinAt.const_add
    apply intervalIntegral.integral_hasDerivWithinAt_right
      (hg.mono (uIcc_subset_Icc ⟨le_rfl, hA.le⟩ hx)).intervalIntegrable
      (hg.stronglyMeasurableAtFilter_nhdsWithin measurableSet_Icc x) (hg x hx)
  exact hP.congr heq (heq hx)

theorem contDiffOn_succ_of_derivative {A : ℝ} (hA : 0 < A) {f g : ℝ → ℝ} {n : ℕ}
    (hg : ContDiffOn ℝ n g (Icc 0 A))
    (hd : ∀ x ∈ Icc 0 A, HasDerivWithinAt f (g x) (Icc 0 A) x) :
    ContDiffOn ℝ (n + 1) f (Icc 0 A) := by
  rw [contDiffOn_succ_iff_derivWithin (uniqueDiffOn_Icc hA)]
  refine ⟨fun x hx => (hd x hx).differentiableWithinAt, by simp, ?_⟩
  apply hg.congr
  intro x hx
  exact (hd x hx).derivWithin ((uniqueDiffOn_Icc hA).uniqueDiffWithinAt hx)

theorem ac_contDiffOn_one_of_continuous {A : ℝ} (hA : 0 < A) {f g : ℝ → ℝ}
    (hf : AbsolutelyContinuousOnInterval f 0 A) (hg : ContinuousOn g (Icc 0 A))
    (hd : deriv f =ᵐ[volume.restrict (Ioo 0 A)] g) : ContDiffOn ℝ 1 f (Icc 0 A) := by
  exact contDiffOn_succ_of_derivative hA (contDiffOn_zero.mpr hg)
    (fun _ hx => ac_hasDerivWithinAt_of_continuous hA hf hg hd hx)

end HotSpots.RealLine
