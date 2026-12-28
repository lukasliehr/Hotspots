import HotSpots.Core.Normalization.GaussianBallOULipschitz

/-! The decaying Lipschitz slope is a bound on the actual Gaussian heat's weak graph gradient. -/
noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1000000
open MeasureTheory Set Metric Filter
open scoped Topology NNReal
namespace HotSpots.WeightedSobolev

theorem graph_gradient_bound_of_closureInput {d : ℕ} {D : Set (Space d)} (W : Weight D)
    (ho : IsOpen D) (hb : Bornology.IsBounded D) [CompactSpace (closure D)]
    [IsFiniteMeasure (volume.restrict D)] (u : graph W) (F : C(closure D, ℝ))
    {L : ℝ≥0} (hL : LipschitzWith L F) (he : scalarMap W u = closureInput W ho hb F) :
    ∀ᵐ x ∂W.measure, ‖gradientMap W u x‖ ≤ (L : ℝ) := by
  apply graph_gradient_bound_of_closure_lipschitz W ho hb u (M := ‖F‖)
  refine ⟨closureExtend F, ?_, fun x _ => closureExtend_norm_le F x, ?_⟩
  · apply LipschitzOnWith.of_dist_le_mul
    intro x hx y hy
    rw [closureExtend_apply _ hx, closureExtend_apply _ hy]
    exact hL.dist_le_mul ⟨x, hx⟩ ⟨y, hy⟩
  · rw [he]
    exact closureInput_ae W ho hb F

end HotSpots.WeightedSobolev
namespace HotSpots.GaussianBall

theorem actual_transverse_ou_gradient (k : ℕ) (L : ℝ≥0)
    (f : C(closure (ouDomain (k + 1)), ℝ)) (hf : LipschitzWith L f) (t : ℝ≥0) (ht : 0 < t) :
    letI : CompactSpace (closure (ouDomain (k + 1))) :=
      isCompact_iff_compactSpace.mp (ouDomain_bounded (k + 1)).isCompact_closure
    letI : IsFiniteMeasure (volume.restrict (ouDomain (k + 1))) :=
      ⟨by simpa using (ouDomain_bounded (k + 1)).measure_lt_top (μ := volume)⟩
    ∀ᵐ y ∂(ouWeight (n := k + 1) (by omega)).measure,
      ‖WeightedSobolev.gradientMap (ouWeight (n := k + 1) (by omega))
        (WeightedSobolev.neumannHeatLift (ouWeight (n := k + 1) (by omega)) (by omega)
          (ouDomain_open (k + 1)) (ouDomain_bounded (k + 1))
          (ouDomain_convex (k + 1)) (ouDomain_nonempty (by omega)) t ht
          (WeightedSobolev.closureInput (ouWeight (n := k + 1) (by omega))
            (ouDomain_open (k + 1)) (ouDomain_bounded (k + 1)) f)) y‖ ≤
        (L : ℝ) * Real.exp (-2 * (t : ℝ)) := by
  letI : CompactSpace (closure (ouDomain (k + 1))) :=
    isCompact_iff_compactSpace.mp (ouDomain_bounded (k + 1)).isCompact_closure
  letI : IsFiniteMeasure (volume.restrict (ouDomain (k + 1))) :=
    ⟨by simpa using (ouDomain_bounded (k + 1)).measure_lt_top (μ := volume)⟩
  obtain ⟨F, hF, hLip⟩ := actual_transverse_ou_lipschitz k L f hf t
  apply WeightedSobolev.graph_gradient_bound_of_closureInput _ (ouDomain_open (k + 1))
    (ouDomain_bounded (k + 1)) _ F hLip
  rw [WeightedSobolev.neumannHeatLift_scalar]
  exact hF.symm

end HotSpots.GaussianBall
