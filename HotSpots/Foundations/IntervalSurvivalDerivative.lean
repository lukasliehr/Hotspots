import HotSpots.Foundations.IntervalSurvivalMonotone

/-! Continuous nonnegative spatial derivative of the actual interval survival heat. -/
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 800000
set_option backward.isDefEq.respectTransparency false
open MeasureTheory Set Filter
open scoped NNReal
namespace HotSpots.Interval
open WeightedSobolev RealLine
variable {A : ℝ} (hA : 0 < A) (W : Weight (domain A))

theorem survival_derivative_exists (w : ℝ → ℝ)
    (hIntegral : ∀ F : Space 1 → ℝ, (∫ x, F x ∂W.measure) = ∫ t in Ioo 0 A, w t * F (point t))
    (hw : ContinuousOn w (Icc 0 A)) (hp : ∀ x ∈ Icc 0 A, 0 < w x)
    (t : ℝ≥0) (ht : 0 < t) :
    ∃ g : ℝ → ℝ, ContinuousOn g (Icc 0 A) ∧
      (∀ x ∈ Icc 0 A, HasDerivWithinAt (survivalValue hA W t ht) (g x) (Icc 0 A) x ∧ 0 ≤ g x) ∧
      g A = 0 := by
  let f : ScalarL2 W := FiniteMean.oneL2 W.measure
  have hz : ∀ᵐ x ∂W.measure, 0 ≤ (-heatCurveDerivative hA W f (t : ℝ)) x := by
    filter_upwards [survival_derivative_nonpositive hA W ht,
      Lp.coeFn_neg (heatCurveDerivative hA W f (t : ℝ))] with x hx he
    rw [he, Pi.neg_apply]
    exact neg_nonneg.mpr hx
  obtain ⟨c, hEnd, he⟩ := source_flux hA W w hIntegral hw hp
    (heatCurveLift hA W f (t : ℝ)).val (-heatCurveDerivative hA W f (t : ℝ))
    (fun v => by
      rw [inner_neg_left]
      have hh := heatCurveDerivative_weak hA W f (t := (t : ℝ)) ht v
      simpa only [neg_neg] using (congrArg Neg.neg hh).symm)
  have hval : EqOn (survivalValue hA W t ht) c.value (Icc 0 A) := by
    have hfun := congrArg (fun u : mixedSpace hA W => weightedRepresentative hA W u.val)
      (heatCurveLift_eq_mixedHeatLift hA W f (t := (t : ℝ)) ht)
    have hh : weightedRepresentative hA W (heatCurveLift hA W f (t : ℝ)).val =
        survivalValue hA W t ht := by
      simpa only [Real.toNNReal_coe, survivalValue, mixedHeatValue, f] using hfun
    intro x hx
    exact (congrFun hh x).symm.trans (he hx)
  have hfc : ContinuousOn c.flux (Icc 0 A) := by
    simpa only [uIcc_of_le hA.le] using c.flux_ac.continuousOn
  refine ⟨fun x => c.flux x / w x, hfc.div hw (fun x hx => (hp x hx).ne'), ?_, ?_⟩
  · intro x hx
    refine ⟨(c.value_derivative x hx).congr_of_mem (fun y hy => hval hy) hx, ?_⟩
    exact div_nonneg (c.flux_nonnegative hA hp
      ((point_restrict (Ioo 0 A)).quasiMeasurePreserving.ae (W.ae_iff.mp hz)) hEnd hx) (hp x hx).le
  · change c.flux A / w A = 0
    rw [hEnd, zero_div]

end HotSpots.Interval
