import HotSpots.Foundations.GaussianMeasureIntegral

/-! Strong L2 differentiation of compactly supported Gaussian measure data,
restricted to a bounded open domain. -/
noncomputable section
set_option autoImplicit false
open MeasureTheory Set Filter Laplacian
open scoped Topology ContDiff
namespace HotSpots.EuclideanHeat
open WeightedSobolev
variable {d : ℕ} {D K : Set (Space d)} (μ : Measure (Space d)) [IsFiniteMeasure μ]
  (hK : IsCompact K) (hμ : ∀ᵐ y ∂μ, y ∈ K)

def logMeasureMap (s : ℝ) : C(closure D, ℝ) :=
  ⟨fun x => logMeasureIntegral μ (s, x),
    (logMeasureIntegral_contDiff μ hK hμ).continuous.comp (continuous_const.prodMk continuous_subtype_val)⟩

def logMeasureDerivativeMap (s : ℝ) : C(closure D, ℝ) :=
  ⟨fun x => logMeasureTimeDerivative μ (s, x),
    (logMeasureTimeDerivative_contDiff μ hK hμ).continuous.comp (continuous_const.prodMk continuous_subtype_val)⟩

variable [CompactSpace (closure D)]

theorem logMeasureMap_continuous : Continuous (logMeasureMap (D := D) μ hK hμ) := by
  apply ContinuousMap.continuous_of_continuous_uncurry
  exact (logMeasureIntegral_contDiff μ hK hμ).continuous.comp
    (continuous_fst.prodMk (continuous_subtype_val.comp continuous_snd))

theorem logMeasureDerivativeMap_continuous : Continuous (logMeasureDerivativeMap (D := D) μ hK hμ) := by
  apply ContinuousMap.continuous_of_continuous_uncurry
  exact (logMeasureTimeDerivative_contDiff μ hK hμ).continuous.comp
    (continuous_fst.prodMk (continuous_subtype_val.comp continuous_snd))

theorem logMeasureMap_hasDerivAt (s : ℝ) :
    HasDerivAt (logMeasureMap (D := D) μ hK hμ) (logMeasureDerivativeMap μ hK hμ s) s :=
  CompactFunction.hasDerivAt (logMeasureDerivativeMap_continuous μ hK hμ)
    (fun r x => logMeasureIntegral_hasDerivAt μ hK hμ r x) s

variable (ho : IsOpen D) (hb : Bornology.IsBounded D) [IsFiniteMeasure (volume.restrict D)]

def measureL2 (t : ℝ) : ScalarL2 (OrdinaryNeumann.weight D) :=
  closureInput (OrdinaryNeumann.weight D) ho hb (logMeasureMap μ hK hμ (Real.log t))

def measureL2TimeDerivative (t : ℝ) : ScalarL2 (OrdinaryNeumann.weight D) :=
  t⁻¹ • closureInput (OrdinaryNeumann.weight D) ho hb (logMeasureDerivativeMap μ hK hμ (Real.log t))

theorem measureL2_hasDerivAt {t : ℝ} (ht : 0 < t) :
    HasDerivAt (measureL2 μ hK hμ ho hb) (measureL2TimeDerivative μ hK hμ ho hb t) t := by
  have hh := ((closureInput (OrdinaryNeumann.weight D) ho hb).hasFDerivAt.comp_hasDerivAt
    (Real.log t) (logMeasureMap_hasDerivAt μ hK hμ (Real.log t))).scomp t (Real.hasDerivAt_log ht.ne')
  exact hh

theorem measureL2TimeDerivative_continuousAt {t : ℝ} (ht : 0 < t) :
    ContinuousAt (measureL2TimeDerivative μ hK hμ ho hb) t :=
  (continuousAt_id.inv₀ ht.ne').smul
    (((closureInput (OrdinaryNeumann.weight D) ho hb).continuous.comp
      (logMeasureDerivativeMap_continuous μ hK hμ)).continuousAt.comp (Real.continuousAt_log ht.ne'))

theorem measureL2_ae {t : ℝ} (ht : 0 < t) :
    measureL2 μ hK hμ ho hb t =ᵐ[(OrdinaryNeumann.weight D).measure] measureIntegral μ t := by
  filter_upwards [closureInput_ae (OrdinaryNeumann.weight D) ho hb (logMeasureMap μ hK hμ (Real.log t)),
    (OrdinaryNeumann.weight D).ae_iff.mpr (ae_restrict_mem ho.measurableSet)] with x hx hxD
  rw [measureL2, hx, closureExtend_apply _ (subset_closure hxD)]
  change logMeasureIntegral μ (Real.log t, x) = measureIntegral μ t x
  rw [logMeasureIntegral_eq, Real.exp_log ht]

theorem measureL2TimeDerivative_ae {t : ℝ} (ht : 0 < t) :
    measureL2TimeDerivative μ hK hμ ho hb t =ᵐ[(OrdinaryNeumann.weight D).measure]
      (Δ (measureIntegral μ t)) := by
  filter_upwards [Lp.coeFn_smul t⁻¹ (closureInput (OrdinaryNeumann.weight D) ho hb
      (logMeasureDerivativeMap μ hK hμ (Real.log t))),
    closureInput_ae (OrdinaryNeumann.weight D) ho hb (logMeasureDerivativeMap μ hK hμ (Real.log t)),
    (OrdinaryNeumann.weight D).ae_iff.mpr (ae_restrict_mem ho.measurableSet)] with x hsm hx hxD
  rw [measureL2TimeDerivative, hsm, Pi.smul_apply, hx, closureExtend_apply _ (subset_closure hxD)]
  change t⁻¹ * logMeasureTimeDerivative μ (Real.log t, x) = _
  rw [logMeasureTimeDerivative_eq μ hK hμ, Real.exp_log ht,
    ← mul_assoc, inv_mul_cancel₀ ht.ne', one_mul]

def measurePair (t : ℝ) (ht : 0 < t) : graph (OrdinaryNeumann.weight D) :=
  Dirichlet.smoothPair ho hb (measureIntegral μ t) ((measureIntegral_contDiff μ hK hμ ht).of_le (by simp))

theorem measurePair_scalar {t : ℝ} (ht : 0 < t) :
    scalarMap (OrdinaryNeumann.weight D) (measurePair μ hK hμ ho hb t ht) =ᵐ[
      (OrdinaryNeumann.weight D).measure] measureIntegral μ t :=
  Dirichlet.smoothPair_scalar ho hb _ _

theorem measurePair_scalar_eq {t : ℝ} (ht : 0 < t) :
    scalarMap (OrdinaryNeumann.weight D) (measurePair μ hK hμ ho hb t ht) = measureL2 μ hK hμ ho hb t :=
  Lp.ext ((measurePair_scalar μ hK hμ ho hb ht).trans (measureL2_ae μ hK hμ ho hb ht).symm)

end HotSpots.EuclideanHeat
