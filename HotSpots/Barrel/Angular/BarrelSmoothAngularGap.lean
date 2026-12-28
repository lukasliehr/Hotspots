import HotSpots.Barrel.Angular.BarrelIntegratedGap

/-! The slice estimate is an inequality for the actual scalar and vector L2
projections, with all integrability supplied by their L2 classes. -/

noncomputable section
set_option autoImplicit false
open MeasureTheory Set Filter
open scoped ENNReal

namespace HotSpots.Barrel

variable {k p : ℕ} [NeZero p] (hp : 0 < p) {D : Set (Space k)} (ho : IsOpen D)
  {R : Space k → ℝ} (hR : ContinuousOn R (closure D)) {w : Space k → ℝ≥0∞} (hw : Measurable w)

theorem scalarRemainder_polar_ae (F : Lp ℝ 2 (weightedVolume p D R w))
    {f : Space (k + p) → ℝ} (hF : F =ᵐ[weightedVolume p D R w] f) :
    polarEquiv hp ho hR hw (F - angularProjection hp ho hR hw F) =ᵐ[
      (weightedPhysicalMeasure p D R w).prod (Polar.sphereProbability p)] polarScalarRemainder f := by
  have hs := (Lp.coeFn_sub F (angularProjection hp ho hR hw F)).trans
    (hF.sub (angularProjection_of_representative hp ho hR hw F hF))
  exact (polarEquiv_ae hp ho hR hw _).trans
    ((weighted_angularAssembly_preserving hp ho hR hw).quasiMeasurePreserving.ae_eq hs)

theorem vectorRemainder_polar_ae (G : Lp (Space (k + p)) 2 (weightedVolume p D R w))
    {g : Space (k + p) → Space (k + p)} (hG : G =ᵐ[weightedVolume p D R w] g) :
    polarEquiv hp ho hR hw (G - angularVectorProjection hp ho hR hw G) =ᵐ[
      (weightedPhysicalMeasure p D R w).prod (Polar.sphereProbability p)] polarVectorRemainder g := by
  have hsub := (weighted_angularAssembly_preserving hp ho hR hw).quasiMeasurePreserving.ae_eq
    (Lp.coeFn_sub G (angularVectorProjection hp ho hR hw G))
  have hg := (weighted_angularAssembly_preserving hp ho hR hw).quasiMeasurePreserving.ae_eq hG
  have hq := angularVectorProjection_polar_ae hp ho hR hw G hG
  filter_upwards [polarEquiv_ae hp ho hR hw (G - angularVectorProjection hp ho hR hw G),
    hsub, hg, hq] with q he hs hGq hQq
  dsimp only [Function.comp_def] at hs hGq
  rw [he, hs]
  change G (angularAssembly k p q) - angularVectorProjection hp ho hR hw G (angularAssembly k p q) = _
  rw [hGq, hQq]
  rfl

theorem smooth_angular_gap (hp₂ : 2 ≤ p) {f : Space (k + p) → ℝ} (hf : ContDiff ℝ 1 f)
    (F : Lp ℝ 2 (weightedVolume p D R w)) (G : Lp (Space (k + p)) 2 (weightedVolume p D R w))
    (hF : F =ᵐ[weightedVolume p D R w] f) (hG : G =ᵐ[weightedVolume p D R w] gradient f)
    {Rstar : ℝ} (hbound : ∀ x ∈ D, R x ≤ Rstar) :
    ((p : ℝ) - 1) * ‖F - angularProjection hp ho hR hw F‖ ^ 2 ≤
      Rstar ^ 2 * ‖G - angularVectorProjection hp ho hR hw G‖ ^ 2 := by
  let Fs := polarEquiv hp ho hR hw (F - angularProjection hp ho hR hw F)
  let Gs := polarEquiv hp ho hR hw (G - angularVectorProjection hp ho hR hw G)
  have hs := scalarRemainder_polar_ae hp ho hR hw F hF
  have hg := vectorRemainder_polar_ae hp ho hR hw G hG
  have hsi := (Lp.memLp Fs).ae_eq hs
  have hgi := (Lp.memLp Gs).ae_eq hg
  have hsquare : Integrable (fun q => (polarScalarRemainder f q) ^ 2)
      ((weightedPhysicalMeasure p D R w).prod (Polar.sphereProbability p)) := by
    simpa only [Real.norm_eq_abs, sq_abs] using hsi.norm.integrable_sq
  have hnF : ‖F - angularProjection hp ho hR hw F‖ ^ 2 =
      ∫ q, (polarScalarRemainder f q) ^ 2
        ∂(weightedPhysicalMeasure p D R w).prod (Polar.sphereProbability p) := by
    rw [← (polarEquiv hp ho hR hw).norm_map, BoundedWeight.l2_norm_sq_integral]
    apply integral_congr_ae
    filter_upwards [hs] with q hq
    rw [hq, Real.norm_eq_abs, sq_abs]
  have hnG : ‖G - angularVectorProjection hp ho hR hw G‖ ^ 2 =
      ∫ q, ‖polarVectorRemainder (gradient f) q‖ ^ 2
        ∂(weightedPhysicalMeasure p D R w).prod (Polar.sphereProbability p) := by
    rw [← (polarEquiv hp ho hR hw).norm_map, BoundedWeight.l2_norm_sq_integral]
    exact integral_congr_ae (hg.mono fun q hq => congrArg (fun v => ‖v‖ ^ 2) hq)
  rw [hnF, hnG]
  exact integrated_angular_gap hp₂ ho hR w hf hbound hsquare hgi.norm.integrable_sq

end HotSpots.Barrel
