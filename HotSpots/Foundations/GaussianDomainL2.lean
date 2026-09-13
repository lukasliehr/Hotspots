import HotSpots.Foundations.GaussianDomainHeat

/-! The Gaussian domain integral as a genuine L2-valued differentiable curve.
The derivative is represented by its classical Laplacian. -/
noncomputable section
set_option autoImplicit false
open MeasureTheory Set Filter Laplacian
open scoped Topology ContDiff
namespace HotSpots.EuclideanHeat
open WeightedSobolev

variable {d : ℕ} {D : Set (Space d)} (ho : IsOpen D) (hb : Bornology.IsBounded D)
  [CompactSpace (closure D)] [IsFiniteMeasure (volume.restrict D)]

def logDomainMap (s : ℝ) : C(closure D, ℝ) :=
  ⟨fun x => logDomainIntegral D (s, x),
    (logDomainIntegral_contDiff ho hb).continuous.comp (continuous_const.prodMk continuous_subtype_val)⟩

def logDomainDerivativeMap (s : ℝ) : C(closure D, ℝ) :=
  ⟨fun x => logDomainTimeDerivative D (s, x),
    (logDomainTimeDerivative_contDiff ho hb).continuous.comp (continuous_const.prodMk continuous_subtype_val)⟩

theorem logDomainMap_continuous : Continuous (logDomainMap ho hb) := by
  apply ContinuousMap.continuous_of_continuous_uncurry
  exact (logDomainIntegral_contDiff ho hb).continuous.comp
    (continuous_fst.prodMk (continuous_subtype_val.comp continuous_snd))

theorem logDomainDerivativeMap_continuous : Continuous (logDomainDerivativeMap ho hb) := by
  apply ContinuousMap.continuous_of_continuous_uncurry
  exact (logDomainTimeDerivative_contDiff ho hb).continuous.comp
    (continuous_fst.prodMk (continuous_subtype_val.comp continuous_snd))

theorem logDomainMap_hasDerivAt (s : ℝ) :
    HasDerivAt (logDomainMap ho hb) (logDomainDerivativeMap ho hb s) s :=
  CompactFunction.hasDerivAt (logDomainDerivativeMap_continuous ho hb)
    (fun r x => logDomainIntegral_hasDerivAt ho hb r x) s

def domainL2 (t : ℝ) : ScalarL2 (OrdinaryNeumann.weight D) :=
  closureInput (OrdinaryNeumann.weight D) ho hb (logDomainMap ho hb (Real.log t))

def domainL2TimeDerivative (t : ℝ) : ScalarL2 (OrdinaryNeumann.weight D) :=
  t⁻¹ • closureInput (OrdinaryNeumann.weight D) ho hb (logDomainDerivativeMap ho hb (Real.log t))

theorem domainL2_hasDerivAt {t : ℝ} (ht : 0 < t) :
    HasDerivAt (domainL2 ho hb) (domainL2TimeDerivative ho hb t) t := by
  have hh := ((closureInput (OrdinaryNeumann.weight D) ho hb).hasFDerivAt.comp_hasDerivAt
    (Real.log t) (logDomainMap_hasDerivAt ho hb (Real.log t))).scomp t (Real.hasDerivAt_log ht.ne')
  exact hh

theorem domainL2TimeDerivative_continuousAt {t : ℝ} (ht : 0 < t) :
    ContinuousAt (domainL2TimeDerivative ho hb) t :=
  (continuousAt_id.inv₀ ht.ne').smul
    (((closureInput (OrdinaryNeumann.weight D) ho hb).continuous.comp
      (logDomainDerivativeMap_continuous ho hb)).continuousAt.comp (Real.continuousAt_log ht.ne'))

theorem domainL2_ae {t : ℝ} (ht : 0 < t) :
    domainL2 ho hb t =ᵐ[(OrdinaryNeumann.weight D).measure] domainIntegral D t := by
  filter_upwards [closureInput_ae (OrdinaryNeumann.weight D) ho hb (logDomainMap ho hb (Real.log t)),
    (OrdinaryNeumann.weight D).ae_iff.mpr (ae_restrict_mem ho.measurableSet)] with x hx hxD
  rw [domainL2, hx, closureExtend_apply _ (subset_closure hxD)]
  change logDomainIntegral D (Real.log t, x) = domainIntegral D t x
  rw [logDomainIntegral_eq, Real.exp_log ht]

theorem domainL2TimeDerivative_ae {t : ℝ} (ht : 0 < t) :
    domainL2TimeDerivative ho hb t =ᵐ[(OrdinaryNeumann.weight D).measure]
      (Δ (domainIntegral D t)) := by
  filter_upwards [Lp.coeFn_smul t⁻¹ (closureInput (OrdinaryNeumann.weight D) ho hb
      (logDomainDerivativeMap ho hb (Real.log t))),
    closureInput_ae (OrdinaryNeumann.weight D) ho hb (logDomainDerivativeMap ho hb (Real.log t)),
    (OrdinaryNeumann.weight D).ae_iff.mpr (ae_restrict_mem ho.measurableSet)] with x hsm hx hxD
  rw [domainL2TimeDerivative, hsm, Pi.smul_apply, hx, closureExtend_apply _ (subset_closure hxD)]
  change t⁻¹ * logDomainTimeDerivative D (Real.log t, x) = _
  rw [logDomainTimeDerivative_eq ho hb, Real.exp_log ht, ← mul_assoc, inv_mul_cancel₀ ht.ne', one_mul]

theorem domainPair_scalar_eq {t : ℝ} (ht : 0 < t) :
    scalarMap (OrdinaryNeumann.weight D) (domainPair ho hb t ht) = domainL2 ho hb t :=
  Lp.ext ((domainPair_scalar ho hb t ht).trans (domainL2_ae ho hb ht).symm)

end HotSpots.EuclideanHeat
