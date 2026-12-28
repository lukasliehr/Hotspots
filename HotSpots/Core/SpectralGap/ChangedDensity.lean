import HotSpots.Core.SpectralGap.WeightProduct

/-! The actual normalized density change h times a bounded positive
domain weight, with its exact integral and probability identities. -/

noncomputable section
set_option autoImplicit false
open MeasureTheory Set Filter

namespace HotSpots.DensityChange

open WeightedSobolev

variable {d : ℕ} {K : Set (Space d)} (W : Weight K) (ho : IsOpen K)
  (h : Space d → ℝ) (hh : ContinuousOn h K) {m M : ℝ} (hm : 0 < m)
  (hl : ∀ x ∈ K, m ≤ h x) (hu : ∀ x ∈ K, h x ≤ M)

def weight (_hn : (∫ x, h x ∂W.measure) = 1) : Weight K :=
  W.mul (continuousDensityWeight ho.measurableSet h hh hm hl hu)

theorem integral_weight (hn : (∫ x, h x ∂W.measure) = 1)
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] (F : Space d → E) :
    (∫ x, F x ∂(weight W ho h hh hm hl hu hn).measure) = ∫ x, h x • F x ∂W.measure :=
  W.integral_mul_real _ (continuousDensityWeight_density ho.measurableSet h hh hm hl hu) F

instance weight_isProbability [IsFiniteMeasure (volume.restrict K)]
    (hn : (∫ x, h x ∂W.measure) = 1) : IsProbabilityMeasure (weight W ho h hh hm hl hu hn).measure := by
  apply isProbabilityMeasure_iff_real.mpr
  have hi := integral_weight W ho h hh hm hl hu hn (fun _ => (1 : ℝ))
  simp only [integral_const, smul_eq_mul, mul_one] at hi
  exact hi.trans hn

include ho hm hl in
theorem sqrt_sq_ae :
    (fun x => Real.sqrt (h x) ^ 2) =ᵐ[W.measure] h := by
  apply W.ae_iff.mpr
  filter_upwards [ae_restrict_mem ho.measurableSet] with x hx
  exact Real.sq_sqrt (hm.le.trans (hl x hx))

include ho hm hl in
theorem integral_sqrt_sq (hn : (∫ x, h x ∂W.measure) = 1) :
    (∫ x, Real.sqrt (h x) ^ 2 ∂W.measure) = 1 :=
  (integral_congr_ae (sqrt_sq_ae W ho h hm hl)).trans hn

theorem integral_sqrt_mul_sq (hn : (∫ x, h x ∂W.measure) = 1) (F : Space d → ℝ) :
    (∫ x, (Real.sqrt (h x) * F x) ^ 2 ∂W.measure) =
      ∫ x, F x ^ 2 ∂(weight W ho h hh hm hl hu hn).measure := by
  rw [integral_weight]
  apply integral_congr_ae
  filter_upwards [sqrt_sq_ae W ho h hm hl] with x hx
  simp only [mul_pow, smul_eq_mul, hx]

theorem integral_sqrt_mul_inner (hn : (∫ x, h x ∂W.measure) = 1) (F : Space d → ℝ) :
    (∫ x, (Real.sqrt (h x) * F x) * Real.sqrt (h x) ∂W.measure) =
      ∫ x, F x ∂(weight W ho h hh hm hl hu hn).measure := by
  rw [integral_weight]
  apply integral_congr_ae
  filter_upwards [sqrt_sq_ae W ho h hm hl] with x hx
  change Real.sqrt (h x) * F x * Real.sqrt (h x) = h x * F x
  calc
    _ = Real.sqrt (h x) ^ 2 * F x := by ring
    _ = _ := congrArg (fun t => t * F x) hx

theorem integral_sqrt_smul_norm_sq (hn : (∫ x, h x ∂W.measure) = 1)
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] (F : Space d → E) :
    (∫ x, ‖Real.sqrt (h x) • F x‖ ^ 2 ∂W.measure) =
      ∫ x, ‖F x‖ ^ 2 ∂(weight W ho h hh hm hl hu hn).measure := by
  rw [integral_weight]
  apply integral_congr_ae
  filter_upwards [sqrt_sq_ae W ho h hm hl] with x hx
  rw [norm_smul, mul_pow, Real.norm_eq_abs, sq_abs, hx]
  rfl

end HotSpots.DensityChange
