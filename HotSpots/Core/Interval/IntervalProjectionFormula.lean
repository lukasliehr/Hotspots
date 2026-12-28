import HotSpots.Core.Interval.IntervalHeatDecay
import HotSpots.Core.Interval.IntervalMixedRealEigen
import HotSpots.Core.Interval.FormGroundProjection

/-! The actual continuous ground projection in the normalized integral
formula, for any continuous nonzero real ground representative. -/

noncomputable section
set_option autoImplicit false
open MeasureTheory Set Filter

namespace HotSpots.Interval

open RealLine WeightedSobolev

theorem mixedProjectionLift_eq_of_scalar {A : ℝ} (hA : 0 < A) (W : Weight (domain A))
    (f : ScalarL2 W) (u : mixedSpace hA W) (r : ℝ)
    (he : mixedProjection hA W f = r • scalarMap W u.val) : mixedProjectionLift hA W f = r • u := by
  apply mixedInclusion_injective hA W
  rw [map_smul]
  change scalarMap W (mixedProjectionLift hA W f).val = r • scalarMap W u.val
  rw [mixedProjectionLift_scalar]
  exact he

theorem mixedProjectionValue_eq_of_real_rep {A : ℝ} (hA : 0 < A) (W : Weight (domain A))
    (f : ScalarL2 W) (u : mixedSpace hA W) (r : ℝ)
    (he : mixedProjection hA W f = r • scalarMap W u.val)
    {F : ℝ → ℝ} (hc : ContinuousOn F (Icc 0 A))
    (hF : F =ᵐ[volume.restrict (Ioo 0 A)] (scalarMap W u.val ∘ point))
    {x : ℝ} (hx : x ∈ Icc 0 A) : mixedProjectionValue hA W f x = r * F x := by
  unfold mixedProjectionValue
  rw [mixedProjectionLift_eq_of_scalar hA W f u r he]
  change weightedRepresentative hA W (r • u.val) x = _
  rw [weightedRepresentative_smul hA W r u.val hx, weightedRepresentative_eq hA W u.val hc hF hx]

theorem scalar_graph_inner_real {A : ℝ} (W : Weight (domain A)) (w : ℝ → ℝ)
    (hIntegral : ∀ F : Space 1 → ℝ, (∫ x, F x ∂W.measure) = ∫ t in Ioo 0 A, w t * F (point t))
    (f : ScalarL2 W) (u : graph W) {F : ℝ → ℝ}
    (hF : (scalarMap W u ∘ point) =ᵐ[volume.restrict (Ioo 0 A)] F) :
    inner ℝ f (scalarMap W u) = ∫ t in Ioo 0 A, w t * f (point t) * F t := by
  rw [scalar_inner_integral W, hIntegral]
  apply integral_congr_ae
  filter_upwards [hF] with t ht
  change scalarMap W u (point t) = F t at ht
  rw [ht]
  ring

theorem mixedProjectionValue_of_real_ground {A : ℝ} (hA : 0 < A) (W : Weight (domain A)) (w : ℝ → ℝ)
    (hIntegral : ∀ F : Space 1 → ℝ, (∫ x, F x ∂W.measure) = ∫ t in Ioo 0 A, w t * F (point t))
    (hgap : mixedValue hA W 0 < mixedValue hA W 1)
    {F G : ℝ → ℝ} (hF : HasWeakDerivative (Ioo 0 A) F G) (h0 : ZeroLeft A F)
    (heq : MixedEquation A (mixedValue hA W 0) w F G)
    (hpos : 0 < ∫ t in Ioo 0 A, w t * (F t) ^ 2) (hc : ContinuousOn F (Icc 0 A))
    (f : ScalarL2 W) {x : ℝ} (hx : x ∈ Icc 0 A) :
    mixedProjectionValue hA W f x =
      F x * ((∫ t in Ioo 0 A, w t * f (point t) * F t) / (∫ t in Ioo 0 A, w t * (F t) ^ 2)) := by
  let u := mixedOfRealPair hA W hF h0
  have hu := mixedOfRealPair_eigen hA W w hIntegral hF h0 heq hpos
  have hproj : mixedProjection hA W f =
      (inner ℝ f (scalarMap W u.val) / ‖scalarMap W u.val‖ ^ 2) • scalarMap W u.val := by
    change Spectral.groundProjection (mixedSpectrum hA W).basis f =
      (inner ℝ f (mixedInclusion hA W u) / ‖mixedInclusion hA W u‖ ^ 2) • mixedInclusion hA W u
    apply Variational.groundProjection_formula (V := mixedSpace hA W) (H := ScalarL2 W)
    · exact hgap
    · exact hu
  have hi : inner ℝ f (scalarMap W u.val) = ∫ t in Ioo 0 A, w t * f (point t) * F t :=
    scalar_graph_inner_real W w hIntegral f u.val (ofRealPair_scalar W hF)
  have hn : ‖scalarMap W u.val‖ ^ 2 = ∫ t in Ioo 0 A, w t * (F t) ^ 2 :=
    ofRealPair_scalar_norm W w hIntegral hF
  rw [mixedProjectionValue_eq_of_real_rep hA W f u _ hproj hc (ofRealPair_scalar W hF).symm hx, hi, hn]
  ring

end HotSpots.Interval
