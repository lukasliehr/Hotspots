import HotSpots.Foundations.IntervalSurvivalDerivative
import HotSpots.Foundations.IntervalSurvivalLipschitz

/-! The exact sharp pointwise derivative bound, including both interval endpoints. -/
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 800000
set_option backward.isDefEq.respectTransparency false
open MeasureTheory Set Filter
open scoped NNReal
namespace HotSpots.IntervalPerturbation
open HotSpots.Interval WeightedSobolev RealLine

theorem survival_sharp_derivative {A a ε : ℝ} (hA : 0 < A) (ha : 0 ≤ a) (hε : 0 ≤ ε)
    (t : ℝ≥0) (ht : 0 < t) :
    ∃ g : ℝ → ℝ, ContinuousOn g (Icc 0 A) ∧ g A = 0 ∧
      ∀ x ∈ Icc 0 A,
        HasDerivWithinAt (survivalValue hA (boundedDensity hA a ε) t ht) (g x) (Icc 0 A) x ∧
        0 ≤ g x ∧ g x ≤ 1 / Real.sqrt (2 * (t : ℝ)) := by
  obtain ⟨g, hgc, hg, hEnd⟩ := survival_derivative_exists hA (boundedDensity hA a ε) (density a ε)
    (continuousWeight_integral_ambient hA _ _ _)
    (density_smooth a ε).continuous.continuousOn (fun x _ => density_pos a ε x) t ht
  have hle : ∀ᵐ x ∂volume.restrict (Ioo 0 A), g x ≤ 1 / Real.sqrt (2 * (t : ℝ)) := by
    filter_upwards [ae_restrict_mem measurableSet_Ioo] with x hx
    have hn := ((hg x (Ioo_subset_Icc_self hx)).1.hasDerivAt (Icc_mem_nhds hx.1 hx.2)).le_of_lipschitzOn
      (Icc_mem_nhds hx.1 hx.2) (survival_lipschitz hA ha hε t ht)
    exact (le_abs_self _).trans hn
  have hall := continuous_le_of_ae hA hgc continuousOn_const hle
  exact ⟨g, hgc, hEnd, fun x hx => ⟨(hg x hx).1, (hg x hx).2, hall x hx⟩⟩

end HotSpots.IntervalPerturbation
