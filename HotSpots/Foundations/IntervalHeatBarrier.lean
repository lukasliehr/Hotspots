import HotSpots.Foundations.IntervalSurvivalMonotone
import HotSpots.Foundations.GraphEvolutionComparison

/-! Static supersolutions give exponential bounds for actual interval heat. -/
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 400000
open MeasureTheory Set Filter
open scoped Topology NNReal
namespace HotSpots.Interval
open WeightedSobolev
variable {A : ℝ} (hA : 0 < A) (W : Weight (domain A))

theorem positivePart_mem_of_left_nonpositive (v : graph W) (hv : weightedLeftTrace hA W v ≤ 0) :
    positivePart W (domain_open A) (domain_bounded A) (domain_convex A) (domain_nonempty hA) v ∈
      mixedSpace hA W := by
  change weightedRepresentative hA W _ 0 = 0
  rw [weightedRepresentative_comp hA W v _ (continuous_id.max continuous_const)
    (positivePart_scalar W (domain_open A) (domain_bounded A) (domain_convex A)
      (domain_nonempty hA) v) ⟨le_rfl, hA.le⟩]
  exact max_eq_right hv

theorem survival_le_exponential_barrier (F : graph W) (c : ℝ)
    (hF : ∀ᵐ x ∂W.measure, 1 ≤ scalarMap W F x)
    (hleft : 0 ≤ weightedLeftTrace hA W F)
    (hweak : ∀ v : mixedSpace hA W, (∀ᵐ x ∂W.measure, 0 ≤ scalarMap W v.val x) →
      c * inner ℝ (scalarMap W F) (scalarMap W v.val) ≤ energy W F v.val)
    {t : ℝ} (ht : 0 < t) :
    ∀ᵐ x ∂W.measure, survival hA W t.toNNReal x ≤ Real.exp (-c * t) * scalarMap W F x := by
  let one := FiniteMean.oneL2 W.measure
  let q : ℝ → graph W := fun s => (heatCurveLift hA W one s).val - Real.exp (-c * s) • F
  let q' : ℝ → ScalarL2 W := fun s => heatCurveDerivative hA W one s -
    (-c * Real.exp (-c * s)) • scalarMap W F
  have hq {s : ℝ} (hs : 0 < s) : scalarMap W (q s) =
      heatCurve hA W one s - Real.exp (-c * s) • scalarMap W F := by
    dsimp only [q]
    rw [map_sub, map_smul, heatCurveLift_scalar hA W one hs]
  have hdexp (s : ℝ) : HasDerivAt (fun r => Real.exp (-c * r)) (-c * Real.exp (-c * s)) s := by
    convert ((hasDerivAt_id s).const_mul (-c)).exp using 1 <;>
      first | rfl | (simp only [mul_one, id_eq]; ring)
  have horder := graph_evolution_nonpositive W (domain_open A) (domain_bounded A)
    (domain_convex A) (domain_nonempty hA) (mixedSpace hA W) q q'
    (one - scalarMap W F) (fun s hs => ?_) (fun s hs => ?_) (fun s hs v hv => ?_) ?_ ?_ ht
  · filter_upwards [horder, Lp.coeFn_sub (heatCurve hA W one t)
      (Real.exp (-c * t) • scalarMap W F),
      Lp.coeFn_smul (Real.exp (-c * t)) (scalarMap W F)] with x hx he hm
    rw [hq ht, he, Pi.sub_apply, hm, Pi.smul_apply, smul_eq_mul] at hx
    exact sub_nonpos.mp hx
  · have hh := (heatCurve_hasDerivAt hA W one hs).sub ((hdexp s).smul_const (scalarMap W F))
    apply hh.congr_of_eventuallyEq
    filter_upwards [eventually_gt_nhds hs] with r hr
    exact hq hr
  · apply positivePart_mem_of_left_nonpositive hA W
    dsimp only [q]
    rw [map_sub, map_smul]
    have hz : weightedLeftTrace hA W (heatCurveLift hA W one s).val = 0 :=
      (heatCurveLift hA W one s).property
    rw [hz, zero_sub, smul_eq_mul]
    exact neg_nonpos.mpr (mul_nonneg (Real.exp_pos _).le hleft)
  · have hh := heatCurveDerivative_weak hA W one hs v
    have hb := mul_le_mul_of_nonneg_left (hweak v hv) (Real.exp_pos (-c * s)).le
    have he : energy W (q s) v.val = energy W (heatCurveLift hA W one s).val v.val -
        Real.exp (-c * s) * energy W F v.val := by
      simp only [q, energy, map_sub, map_smul, inner_sub_left, real_inner_smul_left]
    rw [he]
    simp only [q', inner_sub_left, real_inner_smul_left]
    nlinarith
  · have hh := (heatCurve_tendsto_initial hA W one).sub
      ((((show Continuous (fun r : ℝ => Real.exp (-c * r)) from by fun_prop).tendsto 0).mono_left
        nhdsWithin_le_nhds).smul_const (scalarMap W F))
    simp only [mul_zero, Real.exp_zero, one_smul] at hh
    apply hh.congr'
    filter_upwards [self_mem_nhdsWithin] with s hs
    exact (hq hs).symm
  · filter_upwards [FiniteMean.oneL2_ae W.measure, hF, Lp.coeFn_sub one (scalarMap W F)] with x ho hf he
    rw [he, Pi.sub_apply, show one x = 1 from ho]
    linarith

end HotSpots.Interval
