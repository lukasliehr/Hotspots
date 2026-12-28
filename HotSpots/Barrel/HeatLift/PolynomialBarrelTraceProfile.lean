import HotSpots.Barrel.HeatLift.PolynomialBarrelEigenGradient
import HotSpots.Barrel.HeatLift.BarrelContinuousRadialRepresentative
import HotSpots.Barrel.RadialSpectrum.BarrelContinuousTraceAverage
import HotSpots.Barrel.RadialSpectrum.BarrelActualSpectralLimit
import HotSpots.Barrel.RadialSpectrum.BarrelAverageGraph
import HotSpots.Barrel.HeatLift.PolynomialBarrelHeatGeometry

/-! Continuous pointwise outer profiles for the actual oriented polynomial
barrel eigenfunctions, together with their genuine radial-average
representatives. -/

noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 800000
open MeasureTheory Set Filter Metric
open scoped Topology NNReal ENNReal

namespace HotSpots.Barrel.PolynomialBase
open WeightedSobolev

variable {k : ℕ} {D : Set (Space k)} (B : PolynomialBase D)
  {T : ℝ} {hT : 0 < T} {u : graph B.weight}

def fullEssential (A : ActualSpectralLimit B hT u) (j : ℕ) : ℝ :=
  (eLpNorm (scalarMap (A.tail.family.weight j) (A.data.eigenfunction j))
    (⊤ : ENNReal) (A.tail.family.weight j).measure).toReal

structure TraceProfile (A : ActualSpectralLimit B hT u) (j : ℕ) where
  full : Space (k + A.tail.family.p j) → ℝ
  full_lipschitz : LipschitzWith
    ⟨Real.sqrt (Real.exp 1 * A.tail.family.value j) * B.fullEssential A j, by
      exact mul_nonneg (Real.sqrt_nonneg _) ENNReal.toReal_nonneg⟩ full
  full_rep : scalarMap (A.tail.family.weight j) (A.data.eigenfunction j) =ᵐ[
    (A.tail.family.weight j).measure] full
  radial_pointwise : ∀ z ∈ closure (Barrel.domain (A.tail.family.p j) D
    (A.tail.family.R j)), angularIntegral full z = full z

namespace TraceProfile

variable (A : ActualSpectralLimit B hT u) {j : ℕ}

def outer (P : TraceProfile B A j) : Space k → ℝ :=
  continuousOuterProfile P.full (A.tail.family.R j)

def average (P : TraceProfile B A j) : Space k → ℝ :=
  continuousRadialAverage (A.tail.family.p j) P.full (A.tail.family.R j)

theorem outer_lipschitz (P : TraceProfile B A j) :
    LipschitzOnWith
      (⟨Real.sqrt (Real.exp 1 * A.tail.family.value j) * B.fullEssential A j, by
        exact mul_nonneg (Real.sqrt_nonneg _) ENNReal.toReal_nonneg⟩ * 2)
      P.outer (closure D) := by
  letI : NeZero (A.tail.family.p j) := ⟨A.tail.family.p_pos j |>.ne'⟩
  exact continuousOuterProfile_lipschitzOn (A.tail.family.p_pos j)
    (show (A.tail.family.a j : ℝ) ≤ 1 from (A.tail.family.a_small j).le)
    (A.tail.family.lipschitz j |>.closure (A.tail.family.continuous j))
    P.full_lipschitz

theorem average_lipschitz (P : TraceProfile B A j) :
    LipschitzOnWith
      (⟨Real.sqrt (Real.exp 1 * A.tail.family.value j) * B.fullEssential A j, by
        exact mul_nonneg (Real.sqrt_nonneg _) ENNReal.toReal_nonneg⟩ * 2)
      P.average (closure D) := by
  letI : NeZero (A.tail.family.p j) := ⟨A.tail.family.p_pos j |>.ne'⟩
  exact continuousRadialAverage_lipschitzOn (A.tail.family.p_pos j)
    (show (A.tail.family.a j : ℝ) ≤ 1 from (A.tail.family.a_small j).le)
    (A.tail.family.lipschitz j |>.closure (A.tail.family.continuous j))
    P.full_lipschitz

theorem trace_eq_outer (P : TraceProfile B A j) :
    letI : NeZero (A.tail.family.p j) := ⟨A.tail.family.p_pos j |>.ne'⟩
    B.heatOuterTrace hT (A.tail.family.p j) (A.tail.family.p_pos j)
        (A.tail.large j) (A.data.eigenfunction j) =ᵐ[
          rayParameterMeasure (A.tail.family.p j) D (A.tail.family.R j)
            (A.tail.family.W j).ennDensity] fun y =>
              TraceProfile.outer (B := B) A P y.1 := by
  letI : NeZero (A.tail.family.p j) := ⟨A.tail.family.p_pos j |>.ne'⟩
  letI : IsProbabilityMeasure (weightedVolume (A.tail.family.p j) D
      (A.tail.family.R j) (A.tail.family.W j).ennDensity) :=
    A.tail.family.probability j
  change outerTrace (A.tail.family.p_pos j) (A.tail.family.W j)
      B.domain.2.1 (A.tail.family.continuous j) B.domain
      (radius_concave B.convex _ T)
      (fun x hx => B.radius_positive hT _ (A.tail.positive j) (A.tail.large j) x hx)
      (C := A.tail.family.C j) (A.tail.family.bound j)
      (A.data.eigenfunction j) =ᵐ[
        rayParameterMeasure (A.tail.family.p j) D (A.tail.family.R j)
          (A.tail.family.W j).ennDensity] fun y =>
            TraceProfile.outer (B := B) A P y.1
  have ht := outerTrace_of_continuous_rep (A.tail.family.p_pos j)
    (A.tail.family.W j) B.domain.2.1 (A.tail.family.continuous j)
    B.domain
    (radius_concave B.convex _ T)
    (fun x hx => B.radius_positive hT _ (A.tail.positive j) (A.tail.large j) x hx)
    (C := A.tail.family.C j) (A.tail.family.bound j)
    (A.data.eigenfunction j) P.full_lipschitz.continuous.continuousOn P.full_rep
  filter_upwards [ht, rayParameter_ae_base B.domain.2.1 (A.tail.family.W j).ennDensity]
    with y hy hyD
  rw [hy]
  have hpos := A.tail.family.positive j y.1 hyD
  let r : Polar.PositiveRadius := ⟨A.tail.family.R j y.1, hpos⟩
  have hmean := physicalMean_angularAssembly P.full (y.1, r) y.2
  have hassembly : angularAssembly k (A.tail.family.p j) ((y.1, r), y.2) =
      (coordinates k (A.tail.family.p j)).symm
        (y.1, A.tail.family.R j y.1 • (y.2 : Space (A.tail.family.p j))) := by
    rfl
  have hray := ray_mem_closure (A.tail.family.continuous j)
    (fun x hx => B.radius_positive hT _ (A.tail.positive j) (A.tail.large j) x hx)
    hyD (s := (1 : ℝ)) ⟨by norm_num, le_rfl⟩
  have hang_mem : angularAssembly k (A.tail.family.p j) ((y.1, r), y.2) ∈
      closure (Barrel.domain (A.tail.family.p j) D (A.tail.family.R j)) := by
    rw [hassembly]
    simpa only [rayAssembly_apply hyD, mul_one] using hray
  have hrad := P.radial_pointwise _ hang_mem
  change P.full ((coordinates k (A.tail.family.p j)).symm
      (y.1, A.tail.family.R j y.1 • (y.2 : Space (A.tail.family.p j)))) =
    continuousOuterProfile P.full (A.tail.family.R j) y.1
  rw [← hassembly, ← hrad]
  exact hmean.symm

theorem average_rep (P : TraceProfile B A j) :
    scalarMap B.weight (A.tail.family.average j (A.data.eigenfunction j)) =ᵐ[
      B.weight.measure] P.average := by
  letI : NeZero (A.tail.family.p j) := ⟨A.tail.family.p_pos j |>.ne'⟩
  letI : IsProbabilityMeasure (weightedVolume (A.tail.family.p j) D
      (A.tail.family.R j) (A.tail.family.W j).ennDensity) :=
    A.tail.family.probability j
  have hav := graphAverage_scalar (A.tail.family.p_pos j) (A.tail.family.W j)
    B.domain.2.1 (A.tail.family.continuous j) (A.tail.family.positive j)
    (A.tail.family.lipschitz j) (A.tail.family.bound j)
    (A.tail.family.rmin_pos j) (A.tail.family.lower j) A.tail.family.bounded
    A.tail.family.nonempty (A.tail.family.smoothDensity j) B.weight
    (A.data.eigenfunction j)
  have hprofile := radialScalarMap_of_representative
    (A.tail.family.p_pos j) B.domain.2.1 (A.tail.family.continuous j)
    (A.tail.family.positive j) (A.tail.family.W j).measurable_ennDensity
    (scalarMap (A.tail.family.weight j) (A.data.eigenfunction j)) P.full_rep
  have hprofile' : graphProfileMap (A.tail.family.p_pos j)
      (A.tail.family.W j) B.domain.2.1 (A.tail.family.continuous j)
      (A.tail.family.positive j) (A.data.eigenfunction j) =ᵐ[
        (profileBaseProbability (A.tail.family.p j) D (A.tail.family.R j)
          (A.tail.family.W j).ennDensity).prod (beta (A.tail.family.p j))]
          smoothProfile P.full (A.tail.family.R j) := hprofile
  have havg := ProductAverage.average_congr
    (profileBaseProbability (A.tail.family.p j) D (A.tail.family.R j)
      (A.tail.family.W j).ennDensity) (beta (A.tail.family.p j)) hprofile'
  have hmeasure : profileBaseProbability (A.tail.family.p j) D
      (A.tail.family.R j) (A.tail.family.W j).ennDensity =
        (B.polynomial (A.tail.family.p j) (A.tail.positive j)
          (A.tail.large j)).measure := by
    exact B.barrel_profile hT (A.tail.family.p j) (A.tail.positive j)
      (A.tail.large j)
  have hbaseAC : B.weight.measure ≪
      profileBaseProbability (A.tail.family.p j) D
        (A.tail.family.R j) (A.tail.family.W j).ennDensity := by
    rw [hmeasure]
    exact B.weight.absolutelyContinuous.trans
      (B.polynomial (A.tail.family.p j) (A.tail.positive j)
        (A.tail.large j)).base_absolutelyContinuous
  have havgWeight : ProductAverage.average (beta (A.tail.family.p j))
      (graphProfileMap (A.tail.family.p_pos j) (A.tail.family.W j) B.domain.2.1
        (A.tail.family.continuous j) (A.tail.family.positive j)
        (A.data.eigenfunction j)) =ᵐ[B.weight.measure] P.average := by
    apply hbaseAC.ae_eq
    filter_upwards [havg] with x hx
    simpa only [ProductAverage.average, smoothProfile, continuousRadialAverage,
      TraceProfile.average] using hx
  change scalarMap B.weight
      (graphAverage (A.tail.family.p_pos j) (A.tail.family.W j)
        B.domain.2.1 (A.tail.family.continuous j) (A.tail.family.positive j)
        (A.tail.family.lipschitz j) (A.tail.family.bound j)
        (A.tail.family.rmin_pos j) (A.tail.family.lower j)
        A.tail.family.bounded A.tail.family.nonempty
        (A.tail.family.smoothDensity j) B.weight (A.data.eigenfunction j)) =ᵐ[
          B.weight.measure] P.average
  exact hav.trans havgWeight

end TraceProfile

theorem exists_traceProfile (A : ActualSpectralLimit B hT u) (j : ℕ) :
    Nonempty (TraceProfile B A j) := by
  letI : NeZero (A.tail.family.p j) := ⟨A.tail.family.p_pos j |>.ne'⟩
  letI : IsProbabilityMeasure (weightedVolume (A.tail.family.p j) D
      (A.tail.family.R j) (A.tail.family.W j).ennDensity) :=
    A.tail.family.probability j
  have hvalue : 0 < A.tail.family.value j :=
    B.barrelValue_pos hT _ (A.tail.positive j) (A.tail.large j)
  have hgradient := B.actual_barrel_eigen_gradient hT (A.tail.positive j)
    (A.tail.large j) hvalue (A.data.eigen j)
  obtain ⟨F, hF, hrep, hrad⟩ := exists_global_radial_lipschitz_representative
    (A.tail.family.p_pos j) (A.tail.family.W j) B.domain.2.1
    (A.tail.family.continuous j)
    hgradient.1 (A.tail.family.radial j (A.data.eigenfunction j) (A.data.eigen j))
  exact ⟨⟨F, hF, hrep, hrad⟩⟩

end HotSpots.Barrel.PolynomialBase
