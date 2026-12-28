import HotSpots.Barrel.HeatLift.PolynomialBarrelTraceProfile
import HotSpots.Barrel.OuterTrace.BarrelExponentialEssential
import HotSpots.Heat.Ultracontractivity.ClosureEssentialNorm
import HotSpots.Barrel.Angular.ProductL2Projection

/-! Exact essential norms and the radial barrier bound for the continuous
outer profiles of the selected polynomial-barrel eigenfunctions. -/

noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 800000
open MeasureTheory Set Filter Metric
open scoped Topology NNReal ENNReal

namespace HotSpots.Barrel.PolynomialBase
open WeightedSobolev

variable {k : ℕ} {D : Set (Space k)} (B : PolynomialBase D)
  {T : ℝ} {hT : 0 < T} {u : graph B.weight}

namespace TraceProfile

variable (A : ActualSpectralLimit B hT u) {j : ℕ}

def traceSup (P : TraceProfile B A j) : ℝ :=
  maxOn (closure D) fun x =>
    ‖TraceProfile.outer (B := B) A P x‖

theorem traceSup_attained (P : TraceProfile B A j) :
    ∃ x ∈ closure D, ‖TraceProfile.outer (B := B) A P x‖ = P.traceSup := by
  simpa only [traceSup] using
    (DomainBasics.maxOn_attained B.domain.2.2.1.isCompact_closure
      (B.domain.1.mono subset_closure) P.outer_lipschitz.continuousOn.norm)

theorem traceSup_nonneg (P : TraceProfile B A j) : 0 ≤ P.traceSup := by
  obtain ⟨x, hx, heq⟩ := P.traceSup_attained
  rw [← heq]
  exact norm_nonneg _

theorem outer_memLp_volume (P : TraceProfile B A j) :
    MemLp (TraceProfile.outer (B := B) A P) 2 (volume.restrict D) :=
  memLp_of_continuousOn_closure B.domain.2.1 B.domain.2.2.1
    P.outer_lipschitz.continuousOn

theorem trace_essential_norm (P : TraceProfile B A j) :
    letI : NeZero (A.tail.family.p j) := ⟨A.tail.family.p_pos j |>.ne'⟩
    MemLp (B.heatOuterTrace hT (A.tail.family.p j) (A.tail.family.p_pos j)
      (A.tail.large j) (A.data.eigenfunction j)) (⊤ : ENNReal)
        (rayParameterMeasure (A.tail.family.p j) D (A.tail.family.R j)
          (A.tail.family.W j).ennDensity) ∧
    (eLpNorm (B.heatOuterTrace hT (A.tail.family.p j) (A.tail.family.p_pos j)
      (A.tail.large j) (A.data.eigenfunction j)) (⊤ : ENNReal)
        (rayParameterMeasure (A.tail.family.p j) D (A.tail.family.R j)
          (A.tail.family.W j).ennDensity)).toReal = P.traceSup := by
  letI : NeZero (A.tail.family.p j) := ⟨A.tail.family.p_pos j |>.ne'⟩
  letI : IsProbabilityMeasure (weightedVolume (A.tail.family.p j) D
      (A.tail.family.R j) (A.tail.family.W j).ennDensity) :=
    A.tail.family.probability j
  letI : IsProbabilityMeasure (Polar.sphereProbability (A.tail.family.p j)) :=
    Polar.sphereProbability_isProbability (A.tail.family.p_pos j)
  letI : IsFiniteMeasure (volume.restrict D) :=
    ⟨by simpa using B.domain.2.2.1.measure_lt_top (μ := volume)⟩
  let V := B.polynomial (A.tail.family.p j) (A.tail.positive j) (A.tail.large j)
  have hqMem : MemLp (TraceProfile.outer (B := B) A P)
      (⊤ : ENNReal) V.measure := by
    apply V.memLp_iff.mpr
    apply MemLp.of_bound
      ((P.outer_lipschitz.continuousOn.mono subset_closure).aestronglyMeasurable
        B.domain.2.1.measurableSet) P.traceSup
    filter_upwards [ae_restrict_mem B.domain.2.1.measurableSet] with x hx
    exact (DomainBasics.maxOn_isLUB B.domain.2.2.1.isCompact_closure
      (B.domain.1.mono subset_closure) P.outer_lipschitz.continuousOn.norm).1
        ⟨x, subset_closure hx, rfl⟩
  let qLp : Lp ℝ 2 V.measure := (hqMem.mono_exponent (by simp)).toLp
    (TraceProfile.outer (B := B) A P)
  have hqRep : qLp =ᵐ[V.measure] TraceProfile.outer (B := B) A P :=
    (hqMem.mono_exponent (by simp)).coeFn_toLp
  have hbase := continuous_closure_essential_norm V B.domain.2.1
    B.domain.2.2.1 B.domain.1 qLp P.outer_lipschitz.continuousOn hqRep
  have hmeasure : profileBaseProbability (A.tail.family.p j) D
      (A.tail.family.R j) (A.tail.family.W j).ennDensity = V.measure := by
    exact B.barrel_profile hT (A.tail.family.p j) (A.tail.positive j)
      (A.tail.large j)
  have hqTop : MemLp (fun y : Space k × Polar.UnitSphere (A.tail.family.p j) =>
      TraceProfile.outer (B := B) A P y.1) (⊤ : ENNReal)
      (rayParameterMeasure (A.tail.family.p j) D (A.tail.family.R j)
        (A.tail.family.W j).ennDensity) := by
    rw [rayParameterMeasure, hmeasure]
    exact hqMem.comp_measurePreserving (measurePreserving_fst
      (μ := V.measure) (ν := Polar.sphereProbability (A.tail.family.p j)))
  have htrace := P.trace_eq_outer
  refine ⟨⟨hqTop.1.congr htrace.symm, ?_⟩, ?_⟩
  · rw [eLpNorm_congr_ae htrace]
    exact hqTop.2
  rw [eLpNorm_congr_ae htrace]
  have he : eLpNorm (fun y : Space k × Polar.UnitSphere (A.tail.family.p j) =>
      TraceProfile.outer (B := B) A P y.1) (⊤ : ENNReal)
      (rayParameterMeasure (A.tail.family.p j) D (A.tail.family.R j)
        (A.tail.family.W j).ennDensity) =
      eLpNorm P.outer (⊤ : ENNReal) V.measure := by
    rw [rayParameterMeasure, hmeasure]
    exact eLpNorm_comp_measurePreserving hqMem.1
      (measurePreserving_fst (μ := V.measure)
        (ν := Polar.sphereProbability (A.tail.family.p j)))
  rw [he]
  rw [← eLpNorm_congr_ae (p := (⊤ : ENNReal)) hqRep]
  exact hbase.2.symm

theorem traceSup_pos (P : TraceProfile B A j)
    {c L : ℝ} (hT0 : 0 < T) (hL : 0 ≤ L) (hc : L + 1 < c)
    (hgap : L < (A.tail.family.p j : ℝ) / (8 * T))
    (hlarge : 2 * c ^ 2 * T / A.tail.family.p j ≤ c - L - 1)
    (hlam : A.tail.family.value j ≤ L) : 0 < P.traceSup := by
  letI : NeZero (A.tail.family.p j) := ⟨A.tail.family.p_pos j |>.ne'⟩
  letI : IsProbabilityMeasure (weightedVolume (A.tail.family.p j) D
      (A.tail.family.R j) (A.tail.family.W j).ennDensity) :=
    A.tail.family.probability j
  have hnorm := P.trace_essential_norm
  rw [← hnorm.2]
  exact exponential_eigenfunction_trace_pos (A.tail.family.p_pos j)
    (A.tail.family.W j) B.domain.2.1 (A.tail.family.continuous j) B.domain
    (radius_concave B.convex _ T)
    (fun x hx => B.radius_positive hT _ (A.tail.positive j) (A.tail.large j) x hx)
    (A.tail.family.bound j) hT0 hL hc (A.tail.family.scale j) hgap hlarge hlam
    (A.data.eigen j) hnorm.1

theorem fullEssential_le_traceSup (P : TraceProfile B A j)
    {c L : ℝ} (hT0 : 0 < T) (hL : 0 ≤ L) (hc : L + 1 < c)
    (hgap : L < (A.tail.family.p j : ℝ) / (8 * T))
    (hlarge : 2 * c ^ 2 * T / A.tail.family.p j ≤ c - L - 1)
    (hlam : A.tail.family.value j ≤ L) :
    B.fullEssential A j ≤ Real.exp (c * T) * P.traceSup := by
  letI : NeZero (A.tail.family.p j) := ⟨A.tail.family.p_pos j |>.ne'⟩
  letI : IsProbabilityMeasure (weightedVolume (A.tail.family.p j) D
      (A.tail.family.R j) (A.tail.family.W j).ennDensity) :=
    A.tail.family.probability j
  have hnorm := P.trace_essential_norm
  have h := exponential_eigenfunction_essential (A.tail.family.p_pos j)
    (A.tail.family.W j) B.domain.2.1 (A.tail.family.continuous j) B.domain
    (radius_concave B.convex _ T)
    (fun x hx => B.radius_positive hT _ (A.tail.positive j) (A.tail.large j) x hx)
    (A.tail.family.bound j) hT0 hL hc (A.tail.family.scale j) hgap hlarge hlam
    (A.data.eigen j) hnorm.1
  have hb := h.2
  change B.fullEssential A j ≤ Real.exp (c * T) *
    (eLpNorm (B.heatOuterTrace hT (A.tail.family.p j)
      (A.tail.family.p_pos j) (A.tail.large j) (A.data.eigenfunction j))
      (⊤ : ENNReal) (rayParameterMeasure (A.tail.family.p j) D
        (A.tail.family.R j) (A.tail.family.W j).ennDensity)).toReal at hb
  rw [hnorm.2] at hb
  exact hb

theorem full_pointwise_le_traceSup (P : TraceProfile B A j)
    {c L : ℝ} (hT0 : 0 < T) (hL : 0 ≤ L) (hc : L + 1 < c)
    (hgap : L < (A.tail.family.p j : ℝ) / (8 * T))
    (hlarge : 2 * c ^ 2 * T / A.tail.family.p j ≤ c - L - 1)
    (hlam : A.tail.family.value j ≤ L) :
    ∀ z ∈ closure (Barrel.domain (A.tail.family.p j) D (A.tail.family.R j)),
      |P.full z| ≤ Real.exp (c * T) * P.traceSup := by
  letI : NeZero (A.tail.family.p j) := ⟨A.tail.family.p_pos j |>.ne'⟩
  letI : IsProbabilityMeasure (weightedVolume (A.tail.family.p j) D
      (A.tail.family.R j) (A.tail.family.W j).ennDensity) :=
    A.tail.family.probability j
  have hnorm := P.trace_essential_norm
  have h := exponential_eigenfunction_continuous (A.tail.family.p_pos j)
    (A.tail.family.W j) B.domain.2.1 (A.tail.family.continuous j) B.domain
    (radius_concave B.convex _ T)
    (fun x hx => B.radius_positive hT _ (A.tail.positive j) (A.tail.large j) x hx)
    (A.tail.family.bound j) hT0 hL hc (A.tail.family.scale j) hgap hlarge hlam
    (A.data.eigen j) hnorm.1 P.full_lipschitz.continuous.continuousOn P.full_rep
  change ∀ z ∈ closure (Barrel.domain (A.tail.family.p j) D
    (A.tail.family.R j)), |P.full z| ≤ Real.exp (c * T) *
      (eLpNorm (B.heatOuterTrace hT (A.tail.family.p j)
        (A.tail.family.p_pos j) (A.tail.large j) (A.data.eigenfunction j))
        (⊤ : ENNReal) (rayParameterMeasure (A.tail.family.p j) D
          (A.tail.family.R j) (A.tail.family.W j).ennDensity)).toReal at h
  simpa only [hnorm.2] using h

theorem outer_average_error (P : TraceProfile B A j) {x : Space k} (hx : x ∈ D) :
    |TraceProfile.outer (B := B) A P x -
      TraceProfile.average (B := B) A P x| ≤
      ((⟨Real.sqrt (Real.exp 1 * A.tail.family.value j) * B.fullEssential A j,
          mul_nonneg (Real.sqrt_nonneg _) ENNReal.toReal_nonneg⟩ * 2 : ℝ≥0) : ℝ) *
        (A.tail.family.C j : ℝ) / ((A.tail.family.p j : ℝ) + 1) := by
  exact continuous_trace_average_error (A.tail.family.p_pos j)
    (fun x hx => (A.tail.family.positive j x hx).le)
    (A.tail.family.bound j) P.full_lipschitz hx

end TraceProfile
end HotSpots.Barrel.PolynomialBase
