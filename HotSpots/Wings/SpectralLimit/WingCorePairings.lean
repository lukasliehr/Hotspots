import HotSpots.Wings.SpectralLimit.WingCoreRestriction
import HotSpots.Wings.SpectralLimit.WingOuterPairings

/-! Exact core pairings and means, with both full and outer weighted contributions. -/

noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 800000
open MeasureTheory Set Filter
open scoped NNReal Topology

namespace HotSpots.WeightedSobolev

theorem restriction_scalar_inner {d : ℕ} {D U : Set (Space d)}
    (W : Weight D) (V : Weight U) (hUD : U ⊆ D) (F G : graph W) :
    inner ℝ (scalarMap V (restrictTo W V hUD F)) (scalarMap V (restrictTo W V hUD G)) =
      ∫ z, scalarMap W F z * scalarMap W G z ∂V.measure := by
  rw [scalar_inner_integral]
  exact integral_congr_ae ((restrictTo_scalar W V hUD F).mul (restrictTo_scalar W V hUD G))

end HotSpots.WeightedSobolev

namespace HotSpots.Wing
open WeightedSobolev

variable {n : ℕ} {c m : ℝ} (hc : 0 ≤ c) (hm : 0 < m)
  (hM : ∀ y : Space n, ‖y‖ ≤ 3 * Real.sqrt n → 4 * excessSum c y ≤ m ^ 2)
  (hn : 0 < n) {E : Space (n + 1) → ℝ} {K : ℝ≥0} (hE : LipschitzWith K E)
  (V : Weight (CorePotential.core n))

theorem core_scale_eq_normalization [IsProbabilityMeasure V.measure] {a : ℝ}
    (hscale : coreDensity E =ᵐ[volume.restrict (CorePotential.core n)] (fun z => a * (V.density z : ℝ))) :
    coreNormalization E = a := by
  have h := core_scaled_integral V hscale (fun _ => (1 : ℝ))
  simpa only [mul_one, integral_const, probReal_univ, one_smul, coreNormalization] using h

theorem core_pairing_split (ell : ℝ) {a : ℝ}
    (hscale : coreDensity E =ᵐ[volume.restrict (CorePotential.core n)] (fun z => a * (V.density z : ℝ)))
    (hP : ∀ z ∈ CorePotential.core n, 0 ≤ E z)
    (F G : graph (weight hc hm hM hn hE ell)) :
    a * inner ℝ (scalarMap V (coreRestriction hc hm hM hn hE V ell F))
      (scalarMap V (coreRestriction hc hm hM hn hE V ell G)) =
      (∫ z, scalarMap (weight hc hm hM hn hE ell) F z * scalarMap (weight hc hm hM hn hE ell) G z
        ∂probability hc hm hM hn hE ell) * normalization E c m ell -
      ∫ z in outerDomain n m, density E c m ell z *
        (scalarMap (weight hc hm hM hn hE ell) F z * scalarMap (weight hc hm hM hn hE ell) G z) := by
  let W := weight hc hm hM hn hE ell
  have hcEq := (congrArg (fun r : ℝ => a * r) (restriction_scalar_inner W V (core_subset_domain hm) F G)).trans
    (core_scaled_integral V hscale (fun z => scalarMap W F z * scalarMap W G z)).symm
  have hi : IntegrableOn (fun z => density E c m ell z * (scalarMap W F z * scalarMap W G z)) (domain n m) :=
    (W.integrable_real_density_iff (weight_density hc hm hM hn hE ell) _).mp
      ((Lp.memLp (scalarMap W F)).integrable_mul (Lp.memLp (scalarMap W G)))
  have hsplit := fixed_moment_split hm ell hi hP
  have hp := probability_integral hc hm hM hn hE ell (fun z => scalarMap W F z * scalarMap W G z)
  have hfull := (congrArg (fun t : ℝ => t * normalization E c m ell) hp).trans
    (div_mul_cancel₀ _ (normalization_pos hc hm hM hn hE ell).ne')
  exact hcEq.trans (by rw [hfull]; linarith only [hsplit])

theorem core_mean_split (ell : ℝ) {a : ℝ}
    (hscale : coreDensity E =ᵐ[volume.restrict (CorePotential.core n)] (fun z => a * (V.density z : ℝ)))
    (hP : ∀ z ∈ CorePotential.core n, 0 ≤ E z)
    (F : graph (weight hc hm hM hn hE ell)) :
    a * (∫ z, scalarMap V (coreRestriction hc hm hM hn hE V ell F) z ∂V.measure) =
      (∫ z, scalarMap (weight hc hm hM hn hE ell) F z ∂probability hc hm hM hn hE ell) * normalization E c m ell -
      ∫ z in outerDomain n m, density E c m ell z * scalarMap (weight hc hm hM hn hE ell) F z := by
  let W := weight hc hm hM hn hE ell
  have hcEq := (congrArg (fun r : ℝ => a * r) (integral_congr_ae (restrictTo_scalar W V (core_subset_domain hm) F))).trans
    (core_scaled_integral V hscale (scalarMap W F)).symm
  have hi : IntegrableOn (fun z => density E c m ell z * scalarMap W F z) (domain n m) :=
    (W.integrable_real_density_iff (weight_density hc hm hM hn hE ell) _).mp
      ((Lp.memLp (scalarMap W F)).integrable (by norm_num))
  have hsplit := fixed_moment_split hm ell hi hP
  have hp := probability_integral hc hm hM hn hE ell (scalarMap W F)
  have hfull := (congrArg (fun t : ℝ => t * normalization E c m ell) hp).trans
    (div_mul_cancel₀ _ (normalization_pos hc hm hM hn hE ell).ne')
  exact hcEq.trans (by rw [hfull]; linarith only [hsplit])

end HotSpots.Wing
