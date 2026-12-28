import HotSpots.Core.Normalization.CylinderHeatDerivative
import HotSpots.Heat.Comparison.GraphEvolutionComparison
import HotSpots.Spectrum.Forms.CylinderMixedTruncation

/-! Positive-time weak supersolutions dominate the actual mixed heat from their L2 initial value. -/
noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1200000
open MeasureTheory Set Filter
open scoped Topology
namespace HotSpots.Cylinder
open WeightedSobolev
variable {n : ℕ} {A : ℝ} {B : Set (Space n)} (hA : 0 < A) (ho : IsOpen B)
  (hb : Bornology.IsBounded B) (hc : Convex ℝ B) (hn : B.Nonempty) (W : Weight (domain A B))

theorem mixedHeat_le_supersolution (f : ScalarL2 W)
    (u : ℝ → mixedSpace hA ho hb hc hn W) (u' : ℝ → ScalarL2 W)
    (hd : ∀ t, 0 < t → HasDerivAt (fun r => scalarMap W (u r).val) (u' t) t)
    (hw : ∀ t, 0 < t → ∀ v : mixedSpace hA ho hb hc hn W,
      (∀ᵐ z ∂W.measure, 0 ≤ scalarMap W v.val z) →
      0 ≤ inner ℝ (u' t) (scalarMap W v.val) + energy W (u t).val v.val)
    (hi : Tendsto (fun t => scalarMap W (u t).val) (𝓝[>] 0) (𝓝 f))
    {t : ℝ} (ht : 0 < t) :
    ∀ᵐ z ∂W.measure, mixedHeat hA ho hb hc hn W t.toNNReal f z ≤ scalarMap W (u t).val z := by
  let q : ℝ → mixedSpace hA ho hb hc hn W := fun r => heatCurveLift hA ho hb hc hn W f r - u r
  let q' := fun r => heatCurveDerivative hA ho hb hc hn W f r - u' r
  have hq (r : ℝ) (hr : 0 < r) :
      scalarMap W (q r).val = heatCurve hA ho hb hc hn W f r - scalarMap W (u r).val := by
    change scalarMap W ((heatCurveLift hA ho hb hc hn W f r).val - (u r).val) = _
    rw [map_sub, heatCurveLift_scalar hA ho hb hc hn W f hr]
  have hdq : ∀ r, 0 < r → HasDerivAt (fun s => scalarMap W (q s).val) (q' r) r := by
    intro r hr
    apply ((heatCurve_hasDerivAt hA ho hb hc hn W f hr).sub (hd r hr)).congr_of_eventuallyEq
    filter_upwards [eventually_gt_nhds hr] with s hs
    exact hq s hs
  have hiq : Tendsto (fun r => scalarMap W (q r).val) (𝓝[>] 0) (𝓝 (0 : ScalarL2 W)) := by
    have hh := (heatCurve_tendsto_initial hA ho hb hc hn W f).sub hi
    rw [sub_self] at hh
    apply hh.congr'
    filter_upwards [self_mem_nhdsWithin] with r hr
    exact (hq r hr).symm
  have hh := graph_evolution_nonpositive W (domain_open ho) (domain_bounded hb) (domain_convex hc)
    (domain_nonempty hA hn) (mixedSpace hA ho hb hc hn W) (fun r => (q r).val) q' 0 hdq
    (fun r _ => positivePart_mem_mixedSpace hA ho hb hc hn W (q r))
    (fun r hr v hv => by
      have hh := heatCurveDerivative_weak hA ho hb hc hn W f hr v
      have hu := hw r hr v hv
      change inner ℝ (heatCurveDerivative hA ho hb hc hn W f r - u' r) (scalarMap W v.val) +
        energy W ((heatCurveLift hA ho hb hc hn W f r).val - (u r).val) v.val ≤ 0
      rw [inner_sub_left]
      have he : energy W ((heatCurveLift hA ho hb hc hn W f r).val - (u r).val) v.val =
          energy W (heatCurveLift hA ho hb hc hn W f r).val v.val - energy W (u r).val v.val := by
        simp only [energy, map_sub, inner_sub_left]
      rw [he, hh]
      linarith) hiq
    ((Lp.coeFn_zero ℝ 2 W.measure).mono fun z hz => by rw [hz]; rfl) ht
  rw [hq t ht] at hh
  filter_upwards [hh, Lp.coeFn_sub (heatCurve hA ho hb hc hn W f t) (scalarMap W (u t).val)] with z hz he
  rw [he, Pi.sub_apply] at hz
  exact sub_nonpos.mp hz

end HotSpots.Cylinder
