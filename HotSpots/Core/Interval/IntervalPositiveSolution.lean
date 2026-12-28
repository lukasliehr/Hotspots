import HotSpots.Core.Interval.IntervalClassicalConverse
import HotSpots.Core.Interval.IntervalODETwoSided

/-! A nonnegative, nonzero interval solution with zero right flux is positive
away from the left endpoint. A positive eigenvalue makes its derivative positive. -/

noncomputable section
set_option autoImplicit false
open MeasureTheory Set Filter
open scoped Topology ContDiff

namespace HotSpots.RealLine.ClassicalFlux

variable {A μ : ℝ} {w f g : ℝ → ℝ}

theorem zero_of_zero_at (c : ClassicalFlux A μ w f g)
    (hw : ContinuousOn w (Icc 0 A)) (hp : ∀ t ∈ Icc 0 A, 0 < w t)
    {x : ℝ} (hx : x ∈ Icc 0 A) (hF : c.value x = 0) (hP : c.flux x = 0) :
    ∀ t ∈ Icc 0 A, c.value t = 0 ∧ c.flux t = 0 := by
  have hz := IntervalODE.zero_of_zero_at (fluxSystem_continuous hw hp)
    c.state_continuous c.state_hasDerivWithinAt hx
    (show c.state x = 0 from Prod.ext hF hP)
  intro t ht
  exact ⟨congrArg Prod.fst (hz t ht), congrArg Prod.snd (hz t ht)⟩

theorem value_pos_of_nonneg (c : ClassicalFlux A μ w f g)
    (hw : ContinuousOn w (Icc 0 A)) (hp : ∀ t ∈ Icc 0 A, 0 < w t)
    (hne : ∃ t ∈ Icc 0 A, c.value t ≠ 0)
    (hn : ∀ t ∈ Icc 0 A, 0 ≤ c.value t) (hEnd : c.flux A = 0) :
    ∀ t ∈ Ioc 0 A, 0 < c.value t := by
  intro t ht
  have htC := Ioc_subset_Icc_self ht
  apply lt_of_le_of_ne (hn t htC)
  intro hz
  have hF : c.value t = 0 := hz.symm
  have hP : c.flux t = 0 := by
    rcases lt_or_eq_of_le ht.2 with hlt | rfl
    · have hm : IsLocalMin c.value t := by
        filter_upwards [Icc_mem_nhds ht.1 hlt] with s hs
        show c.value t ≤ c.value s
        rw [hF]
        exact hn s hs
      have hd := hm.hasDerivAt_eq_zero
        ((c.value_derivative t htC).hasDerivAt (Icc_mem_nhds ht.1 hlt))
      have heq := congrArg (fun z : ℝ => z * w t) hd
      rw [div_mul_cancel₀ _ (hp t htC).ne', zero_mul] at heq
      exact heq
    · exact hEnd
  obtain ⟨s, hs, hsne⟩ := hne
  exact hsne (c.zero_of_zero_at hw hp htC hF hP s hs).1

theorem flux_eq_integral (c : ClassicalFlux A μ w f g) (hA : 0 < A)
    (hEnd : c.flux A = 0) {x : ℝ} (hx : x ∈ Icc 0 A) :
    c.flux x = μ * ∫ t in Ioo x A, w t * c.value t := by
  have hPac : AbsolutelyContinuousOnInterval c.flux 0 A := by
    apply ContDiffOn.absolutelyContinuousOnInterval
    simpa only [uIcc_of_le hA.le] using c.flux_contDiff
  have hi := ac_sub_eq_integral hA.le hPac (within_derivative_ae c.flux_derivative)
    hx ⟨hA.le, le_rfl⟩ hx.2
  rw [hEnd, integral_const_mul] at hi
  linarith

theorem derivative_pos_of_value_pos (c : ClassicalFlux A μ w f g) (hA : 0 < A)
    (hw : ContinuousOn w (Icc 0 A)) (hp : ∀ t ∈ Icc 0 A, 0 < w t)
    (hμ : 0 < μ) (hpos : ∀ t ∈ Ioc 0 A, 0 < c.value t) (hEnd : c.flux A = 0) :
    ∀ t ∈ Ico 0 A, 0 < derivWithin c.value (Icc 0 A) t := by
  intro x hx
  have hxC := Ico_subset_Icc_self hx
  rw [c.derivWithin_value hA hxC]
  apply div_pos _ (hp x hxC)
  rw [c.flux_eq_integral hA hEnd hxC]
  apply mul_pos hμ
  rw [← intervalIntegral_eq_setIntegral hx.2.le]
  apply intervalIntegral.intervalIntegral_pos_of_pos_on
    (((hw.mul c.value_contDiff.continuousOn).mono
      (Icc_subset_Icc hx.1 le_rfl)).intervalIntegrable_of_Icc hx.2.le) _ hx.2
  intro t ht
  exact mul_pos (hp t ⟨hx.1.trans ht.1.le, ht.2.le⟩)
    (hpos t ⟨hx.1.trans_lt ht.1, ht.2.le⟩)

end HotSpots.RealLine.ClassicalFlux
