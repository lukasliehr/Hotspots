import HotSpots.Barrel.HeatLift.RadialTimeFlux
import HotSpots.Barrel.HeatLift.CompactWeakDivergence
import HotSpots.Barrel.OuterTrace.BoundedWeakMultiplier
import HotSpots.Sobolev.Calculus.LocalC1Multiplier

/-! The radial heat flux is an actual weak vector field, and its full
integration-by-parts identity holds for compactly supported H1 fiber tests. -/
noncomputable section
set_option autoImplicit false
open MeasureTheory Set Metric Filter
open scoped Topology NNReal ContDiff

namespace HotSpots.Barrel
variable {p : ℕ} (hp : 0 < p) (T : ℝ) {r : ℝ≥0} (hr : 0 < r)
  {I : Set ℝ} {F A : ℝ → ℝ} {M : ℝ≥0}
  (hF : LipschitzOnWith M F I) (hD : ∀ t ∈ I, HasDerivAt F (A t) t)
  (hmap : MapsTo (radialTime p T) (closedBall 0 (r : ℝ)) I)

include hp hF hr hD hmap in
theorem timeFlux_component_weak_pair (i : Fin p) :
    HasH1Gradient (ball (0 : Space p) r) (fun w => timeFlux p T F w i)
      (gradient (fun w => timeFlux p T F w i)) := by
  let B : Set (Space p) := ball 0 (r : ℝ)
  let f := F ∘ radialTime p T
  let η : Space p → ℝ := fun w => (-1 / (p : ℝ)) * w i
  have ho : IsOpen B := isOpen_ball
  have hb : Bornology.IsBounded B := isBounded_ball
  have hc : Convex ℝ B := convex_ball _ _
  have hn : B.Nonempty := ⟨0, by simpa only [B,mem_ball,dist_self] using (show 0 < (r : ℝ) from hr)⟩
  have hfLip : LipschitzOnWith (M * (r / (p : ℝ≥0))) f B :=
    hF.comp ((radialTime_lipschitz hp T r).mono ball_subset_closedBall)
      (hmap.mono_left ball_subset_closedBall)
  have hf := LipschitzAnalysis.hasH1Gradient_of_lipschitzOn_bounded ho hb hfLip
  have hη : ContDiff ℝ 1 η := by
    exact contDiff_const.mul (PiLp.proj (𝕜 := ℝ) 2 (fun _ : Fin p => ℝ) i).contDiff
  have hηw := bounded_contDiff_hasH1Gradient ho hb hη
  obtain ⟨C,hC⟩ := hb.isCompact_closure.exists_bound_of_continuousOn hη.continuous.continuousOn
  obtain ⟨N,hN⟩ := hb.isCompact_closure.exists_bound_of_continuousOn
    (continuous_gradient hη).continuousOn
  have hηb : ∀ᵐ w ∂volume.restrict B, ‖η w‖ ≤ C :=
    (ae_restrict_mem ho.measurableSet).mono fun w hw => hC w (subset_closure hw)
  have hηG : ∀ᵐ w ∂volume.restrict B, ‖gradient η w‖ ≤ N :=
    (ae_restrict_mem ho.measurableSet).mono fun w hw => hN w (subset_closure hw)
  have hprod := hf.bounded_weak_mul ho hb hc hn hηw hηb hηG
  have he : (fun w => η w * f w) = (fun w => timeFlux p T F w i) := by
    funext w
    simp only [η,f,timeFlux,Function.comp_apply,PiLp.smul_apply,smul_eq_mul]
    ring
  have heG : (fun w => η w • gradient f w + f w • gradient η w) =ᵐ[volume.restrict B]
      gradient (fun w => timeFlux p T F w i) := by
    filter_upwards [ae_restrict_mem ho.measurableSet] with w hw
    have hfw : DifferentiableAt ℝ f w :=
      ((hD _ (hmap (ball_subset_closedBall hw))).comp_hasFDerivAt w
        (radialTime_hasFDerivAt hp T w)).differentiableAt
    rw [← he]
    exact (gradient_mul_at (hη.differentiable (by norm_num) w) hfw).symm
  exact hprod.congr (Eventually.of_forall fun w => congrFun he w) heG

include hp hF hr hD hmap in
theorem timeFlux_weak_green {q : Space p → ℝ} {Q : Space p → Space p}
    {S : Set (Space p)} (hS : IsCompact S) (hSB : S ⊆ ball 0 (r : ℝ))
    (hq : HasH1Gradient (ball (0 : Space p) r) q Q)
    (hz : ∀ᵐ w ∂volume.restrict (ball (0 : Space p) r), w ∉ S → q w = 0) :
    (∫ w in ball (0 : Space p) r, inner ℝ (timeFlux p T F w) (Q w)) =
      ∫ w in ball (0 : Space p) r,
        (F (radialTime p T w) - ‖w‖ ^ 2 / (p : ℝ) ^ 2 * A (radialTime p T w)) * q w := by
  have hB : IsBoundedConvexDomain (ball (0 : Space p) r) :=
    ⟨⟨0,by simpa only [mem_ball,dist_self] using (show 0 < (r : ℝ) from hr)⟩,
      isOpen_ball,isBounded_ball,convex_ball _ _⟩
  have hpartials (i : Fin p) : HasWeakPartial (ball (0 : Space p) r) (EuclideanSpace.single i 1)
      (fun w => timeFlux p T F w i)
      (fun w => fderiv ℝ (fun v => timeFlux p T F v i) w (EuclideanSpace.single i 1)) := by
    have h := (timeFlux_component_weak_pair hp T hr hF hD hmap i).weakPartial (EuclideanSpace.single i 1)
    simpa only [inner_gradient_left] using h
  have hi := compact_weak_divergence hB hS hSB hq hz hpartials
  apply hi.trans
  rw [← integral_neg]
  apply integral_congr_ae
  filter_upwards [ae_restrict_mem isOpen_ball.measurableSet] with w hw
  change -(coordinateDivergence (timeFlux p T F) w * q w) = _
  rw [timeFlux_divergence hp T (hD _ (hmap (ball_subset_closedBall hw)))]
  ring

end HotSpots.Barrel
