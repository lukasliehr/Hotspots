import HotSpots.Core.Interval.IntervalInhomogeneousFlux
import HotSpots.Core.Interval.IntervalRealPair
import HotSpots.Core.Interval.IntervalWeightedEvaluation

/-! The flux construction for the actual interval form and an L2 source. -/
noncomputable section
set_option autoImplicit false
open MeasureTheory Set Filter
open scoped Topology
namespace HotSpots.Interval
open RealLine WeightedSobolev
variable {A : ℝ} (hA : 0 < A) (W : Weight (domain A)) (w : ℝ → ℝ)
  (hIntegral : ∀ F : Space 1 → ℝ, (∫ x, F x ∂W.measure) = ∫ t in Ioo 0 A, w t * F (point t))
include hIntegral

theorem source_mixed_equation (u : graph W) (z : ScalarL2 W)
    (heq : ∀ v : mixedSpace hA W, energy W u v.val = inner ℝ z (scalarMap W v.val)) :
    MixedEquation A 1 w (z ∘ point) (coordinate ∘ gradientMap W u ∘ point) := by
  intro v g hv hz
  have hm := real_test_mem_mixed hA W hv hz
  have hh := heq ⟨ofRealPair W hv, hm⟩
  change energy W u (ofRealPair W hv) = inner ℝ z (scalarMap W (ofRealPair W hv)) at hh
  rw [energy_integral, scalar_inner_integral,
    hIntegral (fun x => inner ℝ (gradientMap W u x) (gradientMap W (ofRealPair W hv) x)),
    hIntegral (fun x => z x * scalarMap W (ofRealPair W hv) x)] at hh
  simp only [one_mul]
  calc
    _ = ∫ t in Ioo 0 A, w t * inner ℝ (gradientMap W u (point t))
        (gradientMap W (ofRealPair W hv) (point t)) := by
      apply integral_congr_ae
      filter_upwards [ofRealPair_gradient W hv] with t ht
      simp only [Function.comp_def, inner_eq] at ht ⊢
      rw [ht]
      ring
    _ = ∫ t in Ioo 0 A, w t * (z (point t) * scalarMap W (ofRealPair W hv) (point t)) := hh
    _ = _ := by
      apply integral_congr_ae
      filter_upwards [ofRealPair_scalar W hv] with t ht
      simp only [Function.comp_def] at ht ⊢
      rw [ht]
      ring

theorem source_flux (hw : ContinuousOn w (Icc 0 A)) (hp : ∀ x ∈ Icc 0 A, 0 < w x)
    (u : graph W) (z : ScalarL2 W)
    (heq : ∀ v : mixedSpace hA W, energy W u v.val = inner ℝ z (scalarMap W v.val)) :
    ∃ c : InhomogeneousFlux A w (scalarMap W u ∘ point)
        (coordinate ∘ gradientMap W u ∘ point) (z ∘ point),
      c.flux A = 0 ∧ EqOn (weightedRepresentative hA W u) c.value (Icc 0 A) := by
  have he := source_mixed_equation hA W w hIntegral u z heq
  obtain ⟨c⟩ := exists_inhomogeneousFlux hA hw hp (weak_pair_of_original (hasH1Gradient W u))
    ((W.memLp_iff.mp (Lp.memLp z)).comp_measurePreserving (point_restrict (Ioo 0 A)))
    (by simpa only [one_mul] using mixedEquation_compact_tests hA he)
  refine ⟨c, c.right_flux_zero hA ?_, ?_⟩
  · simpa only [one_mul] using mixedEquation_linear_test hA he
  · exact weightedRepresentative_eq hA W u c.value_contDiff.continuousOn c.value_ae

theorem source_monotone (hw : ContinuousOn w (Icc 0 A)) (hp : ∀ x ∈ Icc 0 A, 0 < w x)
    (u : graph W) (z : ScalarL2 W)
    (heq : ∀ v : mixedSpace hA W, energy W u v.val = inner ℝ z (scalarMap W v.val))
    (hz : ∀ᵐ x ∂W.measure, 0 ≤ z x) :
    MonotoneOn (weightedRepresentative hA W u) (Icc 0 A) := by
  obtain ⟨c, hEnd, he⟩ := source_flux hA W w hIntegral hw hp u z heq
  have hm := c.monotone hA hp
    ((point_restrict (Ioo 0 A)).quasiMeasurePreserving.ae (W.ae_iff.mp hz)) hEnd
  intro x hx y hy hxy
  rw [he hx, he hy]
  exact hm hx hy hxy

end HotSpots.Interval
