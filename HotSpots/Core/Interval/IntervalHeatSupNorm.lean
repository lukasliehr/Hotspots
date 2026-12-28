import HotSpots.Core.Interval.IntervalUniformHeat
import HotSpots.Core.Interval.IntervalProbabilityGround

/-! The uniform interval estimates in the supremum norm of continuous
functions on the closed interval, for arbitrary L-infinity input data. -/

noncomputable section
set_option autoImplicit false
open MeasureTheory Set Filter
open scoped NNReal

namespace HotSpots.Interval

open WeightedSobolev

def mixedHeatContinuous {A : ℝ} (hA : 0 < A) (W : Weight (domain A))
    (t : ℝ≥0) (ht : 0 < t) (f : ScalarL2 W) : C(Icc 0 A, ℝ) :=
  ⟨fun x => mixedHeatValue hA W t ht f x,
    continuousOn_iff_continuous_domRestrict.mp (mixedHeatValue_continuous hA W t ht f)⟩

def mixedProjectionContinuous {A : ℝ} (hA : 0 < A) (W : Weight (domain A))
    (f : ScalarL2 W) : C(Icc 0 A, ℝ) :=
  ⟨fun x => mixedProjectionValue hA W f x,
    continuousOn_iff_continuous_domRestrict.mp
      (weightedRepresentative_continuous hA W (mixedProjectionLift hA W f).val)⟩

end HotSpots.Interval

namespace HotSpots.IntervalPerturbation

open HotSpots.Interval WeightedSobolev

def boundedInput {A : ℝ} (hA : 0 < A) (a ε : ℝ)
    (f : Lp ℝ (⊤ : ENNReal) (probabilityWeight hA a ε).measure) :
    ScalarL2 (probabilityWeight hA a ε) :=
  ((Lp.memLp f).mono_exponent (show (2 : ENNReal) ≤ ⊤ from le_top)).toLp f

theorem boundedInput_ae {A : ℝ} (hA : 0 < A) (a ε : ℝ)
    (f : Lp ℝ (⊤ : ENNReal) (probabilityWeight hA a ε).measure) :
    boundedInput hA a ε f =ᵐ[(probabilityWeight hA a ε).measure] f :=
  MemLp.coeFn_toLp _

theorem boundedInput_ae_norm_le {A : ℝ} (hA : 0 < A) (a ε : ℝ)
    (f : Lp ℝ (⊤ : ENNReal) (probabilityWeight hA a ε).measure) :
    ∀ᵐ y ∂(probabilityWeight hA a ε).measure, ‖boundedInput hA a ε f y‖ ≤ ‖f‖ := by
  have hfin : eLpNormEssSup f (probabilityWeight hA a ε).measure ≠ ⊤ := by
    simpa only [eLpNorm_exponent_top] using (Lp.memLp f).2.ne
  filter_upwards [boundedInput_ae hA a ε f, ae_le_eLpNormEssSup (f := ⇑f)] with y hy hb
  rw [hy]
  simpa [Lp.norm_def, eLpNorm_exponent_top] using ENNReal.toReal_mono hfin hb

theorem uniform_heat_sup_norm {A a : ℝ} (hA : 0 < A) (ha : 0 ≤ a) :
    ∃ ε₀ C γ : ℝ, 0 < ε₀ ∧ 0 < C ∧ 0 < γ ∧
      ∀ ε ∈ Icc 0 ε₀, ∀ t : ℝ≥0, ∀ ht : 1 ≤ t,
        ∀ f : Lp ℝ (⊤ : ENNReal) (probabilityWeight hA a ε).measure,
          ‖Real.exp (mixedValue hA a ε 0 * (t : ℝ)) •
              mixedHeatContinuous hA (probabilityWeight hA a ε) t (heatTimePos t ht) (boundedInput hA a ε f) -
              mixedProjectionContinuous hA (probabilityWeight hA a ε) (boundedInput hA a ε f)‖ ≤
            C * Real.exp (-γ * (t : ℝ)) * ‖f‖ ∧
          ‖mixedHeatContinuous hA (probabilityWeight hA a ε) t (heatTimePos t ht) (boundedInput hA a ε f)‖ ≤
            C * Real.exp (-mixedValue hA a ε 0 * (t : ℝ)) * ‖f‖ := by
  obtain ⟨ε₀, C, γ, hε₀, hC, hγ, hb⟩ := uniform_heat_bounds hA ha
  refine ⟨ε₀, C, γ, hε₀, hC, hγ, ?_⟩
  intro ε hε t ht f
  have h := hb ε hε t ht (boundedInput hA a ε f) ‖f‖ (norm_nonneg f) (boundedInput_ae_norm_le hA a ε f)
  constructor
  · apply (ContinuousMap.norm_le _ (by positivity)).mpr
    intro x
    exact (h x x.property).1
  · apply (ContinuousMap.norm_le _ (by positivity)).mpr
    intro x
    exact (h x x.property).2

end HotSpots.IntervalPerturbation
