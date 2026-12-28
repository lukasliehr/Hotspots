import HotSpots.Core.Interval.IntervalPotentialVariance
import HotSpots.Core.Interval.IntervalTranslation
import HotSpots.Sobolev.Cylinder.SlabFiberGreen

/-! The curvature variance bound on every real interval (a,b). Both the
potential and arbitrary weak pair are translated; normalization is exact. -/

noncomputable section
set_option autoImplicit false
open MeasureTheory Set

namespace HotSpots.ContinuousInterval

theorem probability_integral_shift {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {a b : ℝ} (hab : a < b) (w : ℝ → ℝ)
    (hw : ContinuousOn w (Icc a b)) (hp : ∀ x ∈ Icc a b, 0 < w x) (F : ℝ → E) :
    (∫ x, F (x + a) ∂probability (sub_pos.mpr hab) (fun x => w (x + a))
      (hw.comp (continuous_id.add_const a).continuousOn (RealLine.add_mapsTo_closed_interval a b))
      (fun x hx => hp (x + a) (RealLine.add_mapsTo_closed_interval a b hx))) =
      ∫ x, F x ∂probability hab w hw hp := by
  rw [probability_integral, probability_integral,
    RealLine.integral_add_interval hab.le w,
    RealLine.integral_add_interval hab.le (fun x => w x • F x)]

end HotSpots.ContinuousInterval

namespace HotSpots.IntervalCurvature

open ProbabilityVariance

theorem interval_curvature_gap {a b ρ : ℝ} (hab : a < b) (U : ℝ → ℝ)
    (hU : ContDiffOn ℝ 2 U (Icc a b)) (hρ : 0 < ρ)
    (hl : ∀ x ∈ Icc a b, ρ ≤ derivWithin (derivWithin U (Icc a b)) (Icc a b) x)
    {f g : ℝ → ℝ} (hf : RealLine.HasWeakDerivative (Ioo a b) f g) :
    variance (ContinuousInterval.probability hab (fun x => Real.exp (-U x))
      hU.neg.exp.continuousOn (fun x _ => Real.exp_pos (-U x))) f ≤
      ρ⁻¹ * ∫ x, g x ^ 2 ∂ContinuousInterval.probability hab (fun x => Real.exp (-U x))
        hU.neg.exp.continuousOn (fun x _ => Real.exp_pos (-U x)) := by
  have hshift : ContDiffOn ℝ 2 (fun x => U (x + a)) (Icc 0 (b - a)) :=
    RealLine.contDiffOn_add_interval hU
  have hlshift : ∀ x ∈ Icc 0 (b - a), ρ ≤
      derivWithin (derivWithin (fun y => U (y + a)) (Icc 0 (b - a))) (Icc 0 (b - a)) x := by
    intro x hx
    rw [RealLine.second_derivWithin_add_interval hab hU hx]
    exact hl (x + a) (RealLine.add_mapsTo_closed_interval a b hx)
  have hi := potential_real_variance (sub_pos.mpr hab) (fun x => U (x + a)) hshift hρ hlshift
    hf.translate_interval
  have hm := ContinuousInterval.probability_integral_shift hab (fun x => Real.exp (-U x))
    hU.neg.exp.continuousOn (fun x _ => Real.exp_pos (-U x)) f
  have hs := ContinuousInterval.probability_integral_shift hab (fun x => Real.exp (-U x))
    hU.neg.exp.continuousOn (fun x _ => Real.exp_pos (-U x)) (fun x => f x ^ 2)
  have hg := ContinuousInterval.probability_integral_shift hab (fun x => Real.exp (-U x))
    hU.neg.exp.continuousOn (fun x _ => Real.exp_pos (-U x)) (fun x => g x ^ 2)
  unfold variance at hi ⊢
  rw [hs, hm, hg] at hi
  exact hi

end HotSpots.IntervalCurvature
