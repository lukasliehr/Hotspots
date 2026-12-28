import HotSpots.Wings.SpectralLimit.WeightedL2ZeroExtension
import HotSpots.Wings.SpectralLimit.WingCorePairings

/-! Exact varying-probability L2 distance to the measurable core zero extension. -/

noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 800000
open MeasureTheory Set Filter Metric
open scoped NNReal Topology

namespace HotSpots.Wing
open WeightedSobolev

variable {n : ℕ} {c m : ℝ} (hc : 0 ≤ c) (hm : 0 < m)
  (hM : ∀ y : Space n, ‖y‖ ≤ 3 * Real.sqrt n → 4 * excessSum c y ≤ m ^ 2)
  (hn : 0 < n) {E : Space (n + 1) → ℝ} {K : ℝ≥0} (hE : LipschitzWith K E)
  (V : Weight (CorePotential.core n))

theorem zeroError_probability_memLp (ell : ℝ) (F : graph (weight hc hm hM hn hE ell)) (u : ScalarL2 V) :
    MemLp (fun z => scalarMap (weight hc hm hM hn hE ell) F z - scalarZeroExtension V u z) 2
      (probability hc hm hM hn hE ell) :=
  (probabilityWeight hc hm hM hn hE ell).memLp_iff.mpr ((weight hc hm hM hn hE ell).memLp_iff.mp
    (scalarZeroError_memLp (weight hc hm hM hn hE ell) V (Cylinder.slab_open isOpen_ball).measurableSet
      (scalarMap (weight hc hm hM hn hE ell) F) u))

def zeroExtensionDistance (ell : ℝ) (F : graph (weight hc hm hM hn hE ell)) (u : ScalarL2 V) : ℝ :=
  ‖(zeroError_probability_memLp hc hm hM hn hE V ell F u).toLp
    (fun z => scalarMap (weight hc hm hM hn hE ell) F z - scalarZeroExtension V u z)‖

theorem zeroExtensionDistance_square (ell : ℝ) {a : ℝ}
    (hscale : coreDensity E =ᵐ[volume.restrict (CorePotential.core n)] (fun z => a * (V.density z : ℝ)))
    (hP : ∀ z ∈ CorePotential.core n, 0 ≤ E z)
    (F : graph (weight hc hm hM hn hE ell)) (u : ScalarL2 V) :
    zeroExtensionDistance hc hm hM hn hE V ell F u ^ 2 =
      (a / normalization E c m ell) * ‖scalarMap V (coreRestriction hc hm hM hn hE V ell F) - u‖ ^ 2 +
      (∫ z in outerDomain n m, scalarMap (weight hc hm hM hn hE ell) F z ^ 2 ∂probability hc hm hM hn hE ell) := by
  let W := weight hc hm hM hn hE ell
  let err := fun z => scalarMap W F z - scalarZeroExtension V u z
  have hmem := scalarZeroError_memLp W V (Cylinder.slab_open isOpen_ball).measurableSet (scalarMap W F) u
  have hprod := hmem.integrable_mul hmem
  change Integrable (fun z => err z * err z) W.measure at hprod
  have hi : IntegrableOn (fun z => density E c m ell z * err z ^ 2) (Wing.domain n m) :=
    (W.integrable_real_density_iff (weight_density hc hm hM hn hE ell) _).mp
      (by simpa only [pow_two] using hprod)
  have hsplit := fixed_moment_split hm ell hi hP
  have hcore : (∫ z in CorePotential.core n, coreDensity E z * err z ^ 2) =
      a * ‖scalarMap V (coreRestriction hc hm hM hn hE V ell F) - u‖ ^ 2 :=
    (core_scaled_integral V hscale (fun z => err z ^ 2)).trans
      (congrArg (fun t : ℝ => a * t) (scalarZeroError_core_square W V
        (Cylinder.slab_open isOpen_ball).measurableSet (core_subset_domain hm) F u))
  have houter : (∫ z in outerDomain n m, density E c m ell z * err z ^ 2) =
      scalarMass hc hm hM hn hE ell F (outerDomain n m) := by
    apply integral_congr_ae
    filter_upwards [ae_restrict_mem (outerDomain_measurable n m)] with z hz
    have hnot : z ∉ CorePotential.core n := fun h => hz.2 (subset_closure h)
    simp only [err, scalarZeroExtension, indicator_of_notMem hnot, sub_zero]
    rfl
  have hfull : (∫ z in Wing.domain n m, density E c m ell z * err z ^ 2) =
      a * ‖scalarMap V (coreRestriction hc hm hM hn hE V ell F) - u‖ ^ 2 +
        scalarMass hc hm hM hn hE ell F (outerDomain n m) := by
    rw [hcore, houter] at hsplit
    linarith only [hsplit]
  unfold zeroExtensionDistance
  rw [real_norm_toLp_sq, probability_integral]
  change (∫ z in Wing.domain n m, density E c m ell z * err z ^ 2) / normalization E c m ell = _
  rw [hfull, probability_setIntegral hc hm hM hn hE ell (outerDomain_measurable n m) (fun _ hz => hz.1)]
  simp only [scalarMass]
  ring

end HotSpots.Wing
