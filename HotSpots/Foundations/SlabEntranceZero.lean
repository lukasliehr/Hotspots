import HotSpots.Foundations.SlabRestrictedEigenTests

/-! The complete interior-face zero-extension contract. The smaller weight
and every extended test are constructed from the actual full-domain weight. -/

noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 800000
open MeasureTheory Set Filter

namespace HotSpots.Cylinder

open WeightedSobolev

theorem actual_zero_entrance_extension {n : ℕ} {a c b : ℝ} {B : Set (Space n)}
    (hac : a < c) (hcb : c < b) (ho : IsOpen B) (hb : Bornology.IsBounded B)
    (hc : Convex ℝ B) (hn : B.Nonempty) (W : Weight (slab a b B)) :
    ∃ V : Weight (slab c b B),
      V.measure = W.measure.restrict (slab c b B) ∧
      (∀ u : graph V, weightedSlabTrace hcb ho hb hc hn false V u = 0 →
        ∃ v : graph W,
          (scalarMap W v =ᵐ[volume.restrict (slab a c B)] (fun _ => 0)) ∧
          (gradientMap W v =ᵐ[volume.restrict (slab a c B)] (fun _ => 0)) ∧
          (scalarMap W v =ᵐ[V.measure] scalarMap V u) ∧
          (gradientMap W v =ᵐ[V.measure] gradientMap V u) ∧
          ‖scalarMap W v‖ ^ 2 = ‖scalarMap V u‖ ^ 2 ∧
          energy W v v = energy V u u ∧ ‖v‖ = ‖u‖) ∧
      (∀ (μ : ℝ) (F : graph W), IsFormEigenfunction W μ F →
        ∀ u : graph V, weightedSlabTrace hcb ho hb hc hn false V u = 0 →
          energy V (restrictTo W V (slab_mono hac.le le_rfl) F) u =
            μ * inner ℝ (scalarMap V (restrictTo W V (slab_mono hac.le le_rfl) F)) (scalarMap V u)) := by
  let V : Weight (slab c b B) := rightSlabWeight hac.le W
  have hV : V.measure = (rightSlabWeight hac.le W).measure := rfl
  refine ⟨V, W.measure_restrictDomain (slab_mono hac.le le_rfl) (slab_open ho).measurableSet, ?_, ?_⟩
  · intro u h0
    let v := weightedZeroRightExtension hac hcb ho hb hc hn W V u h0
    refine ⟨v, ?_, ?_, weightedZeroRightExtension_scalar_right hac hcb ho hb hc hn W V u h0,
      weightedZeroRightExtension_gradient_right hac hcb ho hb hc hn W V u h0,
      zeroExtension_scalar_norm_sq hac hcb ho hb hc hn W V hV u h0,
      zeroExtension_energy hac hcb ho hb hc hn W V hV u h0,
      zeroExtension_graph_norm hac hcb ho hb hc hn W V hV u h0⟩
    · exact (leftSlabWeight hcb.le W).ae_iff.mp
        (weightedZeroRightExtension_scalar_left hac hcb ho hb hc hn W V u h0 (leftSlabWeight hcb.le W))
    · exact (leftSlabWeight hcb.le W).ae_iff.mp
        (weightedZeroRightExtension_gradient_left hac hcb ho hb hc hn W V u h0 (leftSlabWeight hcb.le W))
  · intro μ F hF u h0
    exact restricted_eigenfunction_zero_entrance_tests hac hcb ho hb hc hn W V hV hF u h0

end HotSpots.Cylinder
