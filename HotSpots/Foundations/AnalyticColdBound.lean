import HotSpots.Foundations.CoreColdBarrier
import HotSpots.Foundations.CoreMixedDetector
import HotSpots.Foundations.CorePotentialRegularity

/-! The uniform cold estimate for the actual normalized core, with parameters
chosen before the dimension. Its elliptic proof is independent of a heat-time choice. -/
noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 400000
open MeasureTheory Set Filter Metric ProbabilityTheory
open scoped NNReal Topology ContDiff
namespace HotSpots.CoreCold
open Cylinder WeightedSobolev CoreParameter

variable {ψ : ℝ → ℝ} {D b : ℝ} (hD : 0 ≤ D) (hψ : ContDiff ℝ 1 ψ)
  (hb : 2 ≤ b) (β : ℝ)

def coreWeight (n : ℕ) : Weight (domain 4 (ball (0 : Space n) (2 * Real.sqrt n))) :=
  CoreMixed.ballWeight IntervalBaseline.length_pos (div_nonneg hD (Nat.cast_nonneg n))
    (CoreMixed.parameterFamily ψ β b n) (CoreMixed.parameterFamily_measurable hψ β b n)
    (fun y _ => CoreMixed.parameterFamily_range ψ β hb n y)

def coreSpace {n : ℕ} (hn : 0 < n) : Submodule ℝ (graph (coreWeight hD hψ hb β n)) :=
  mixedSpace IntervalBaseline.length_pos isOpen_ball isBounded_ball (convex_ball _ _)
    (nonempty_ball.mpr (ProductGaussian.core_radius_pos hn)) (coreWeight hD hψ hb β n)

theorem coreWeight_density (n : ℕ) :
    (fun z => ((coreWeight hD hψ hb β n).density z : ℝ)) =ᵐ[
      volume.restrict (domain 4 (ball (0 : Space n) (2 * Real.sqrt n)))]
      ConditionalKernel.jointDensity (D / n) (parameter ψ β GaussianStatistics.baselineExcess b) :=
  CoreMixed.ballWeight_density _ _ _ _ _

theorem coreValue_eq_mixed {n : ℕ} (hn : 0 < n) :
    CoreMixed.coreValue hD hψ hb β n =
      mixedValue IntervalBaseline.length_pos isOpen_ball isBounded_ball (convex_ball _ _)
        (nonempty_ball.mpr (ProductGaussian.core_radius_pos hn)) (coreWeight hD hψ hb β n) 0 := by
  rw [CoreMixed.coreValue, CoreMixed.sequenceValue, dif_pos hn]
  rfl

/-- A choice of the actual core eigenfunction, in the stipulated signed maximum normalization. -/
structure NormalizedCore {n : ℕ} (hn : 0 < n) where
  pair : coreSpace hD hψ hb β hn
  value : Space (n + 1) → ℝ
  eigen : ∀ v : coreSpace hD hψ hb β hn,
    energy (coreWeight hD hψ hb β n) pair.val v.val =
      CoreMixed.coreValue hD hψ hb β n *
        inner ℝ (scalarMap (coreWeight hD hψ hb β n) pair.val) (scalarMap (coreWeight hD hψ hb β n) v.val)
  continuous : ContinuousOn value (closure (domain 4 (ball (0 : Space n) (2 * Real.sqrt n))))
  representative : scalarMap (coreWeight hD hψ hb β n) pair.val =ᵐ[(coreWeight hD hψ hb β n).measure] value
  maximum : maxOn (closure (domain 4 (ball (0 : Space n) (2 * Real.sqrt n)))) value = 1

omit hψ hb hD β in
theorem actual_core_cold_tail (hsmooth : ContDiff ℝ ∞ ψ) (hcompact : HasCompactSupport ψ)
    {β c : ℝ} (hβ : 0 < β) (hc : 0 < c)
    (hneg : (∫ r, ψ r ∂gaussianReal 0 (1 / 2)) ≤ -β)
    {b D : ℝ} (hb : 2 ≤ b) (hD : 0 ≤ D)
    (hdrift : drift (detectorFirst ψ) c GaussianStatistics.baselineExcess ≤ b) :
    ∀ᶠ n : ℕ in atTop, ∀ hn : 0 < n,
      ∀ u : NormalizedCore hD (hsmooth.of_le (by simp)) hb β hn,
      ∀ x ∈ Icc (0 : ℝ) 4, ∀ y ∈ closedBall (0 : Space n) (2 * Real.sqrt n),
        cold ψ c GaussianStatistics.baselineExcess y → u.value (point n (x, y)) < 1 / 10 := by
  have hψ₁ : ContDiff ℝ 1 ψ := hsmooth.of_le (by simp)
  have hlim := (CoreMixed.core_asymptotics hD hψ₁ hb β hcompact hβ hneg).2
  have hbase : IntervalBaseline.eigenvalue < 2 :=
    IntervalBaseline.eigenvalue_bounds.2.trans_le (min_le_right _ _)
  have hev := hlim.eventually (eventually_lt_nhds hbase)
  filter_upwards [eventual_halfPotential_lipschitz hsmooth hcompact β GaussianStatistics.baselineExcess hb hD,
    hev] with n hLip heigen
  intro hn u x hx y hy hyc
  let W := coreWeight hD hψ₁ hb β n
  have hEvBound : CoreMixed.coreValue hD hψ₁ hb β n ∈ Icc 0 2 := by
    refine ⟨?_, heigen.le⟩
    rw [coreValue_eq_mixed hD hψ₁ hb β hn]
    exact (mixed_ground_positive IntervalBaseline.length_pos isOpen_ball isBounded_ball
      (convex_ball _ _) (nonempty_ball.mpr (ProductGaussian.core_radius_pos hn)) W).le
  have hub : ∀ᵐ z ∂W.measure, u.value z ≤ 1 := by
    apply W.ae_iff.mpr
    filter_upwards [ae_restrict_mem (domain_open isOpen_ball).measurableSet] with z hz
    have hh := (StatementAudit.maxOn_isLUB (domain_bounded isBounded_ball).isCompact_closure
      ((domain_nonempty IntervalBaseline.length_pos (nonempty_ball.mpr (ProductGaussian.core_radius_pos hn))).mono subset_closure)
      u.continuous).1 ⟨z, subset_closure hz, rfl⟩
    rwa [u.maximum] at hh
  have hh := pointwise_cold_bound hsmooth hcompact hβ hc GaussianStatistics.baselineExcess_pos hdrift hD hn
    hLip.2 W (coreWeight_density hD hψ₁ hb β n) hEvBound u.pair u.eigen u.continuous u.representative hub hx hy hyc
  linarith

omit hψ hb hD β in
theorem actual_cold_bound (hsmooth : ContDiff ℝ ∞ ψ) (hcompact : HasCompactSupport ψ)
    {β c : ℝ} (hβ : 0 < β) (hc : 0 < c)
    (hneg : (∫ r, ψ r ∂gaussianReal 0 (1 / 2)) ≤ -β) :
    ∃ τ b D : ℝ, 0 < τ ∧ 2 < b ∧ 0 < D ∧
      (K₁ ψ β GaussianStatistics.baselineExcess b) ^ 2 / 2 < D ∧
      ∃ hb : 2 ≤ b, ∃ hD : 0 ≤ D,
        ∀ᶠ n : ℕ in atTop, ∀ hn : 0 < n,
          ∀ u : NormalizedCore hD (hsmooth.of_le (by simp)) hb β hn,
          ∀ x ∈ Icc (0 : ℝ) 4, ∀ y ∈ closedBall (0 : Space n) (2 * Real.sqrt n),
            cold ψ c GaussianStatistics.baselineExcess y → u.value (point n (x, y)) < 1 / 10 := by
  let b := drift (detectorFirst ψ) c GaussianStatistics.baselineExcess
  have hb : 2 < b := drift_gt_two _ _ _
  let D := (K₁ ψ β GaussianStatistics.baselineExcess b) ^ 2 / 2 + 1
  have hD : 0 < D := by dsimp [D]; positivity
  refine ⟨1 / 2, b, D, by norm_num, hb, hD, by dsimp [D]; linarith, hb.le, hD.le, ?_⟩
  exact actual_core_cold_tail hsmooth hcompact hβ hc hneg hb.le hD.le le_rfl

end HotSpots.CoreCold
