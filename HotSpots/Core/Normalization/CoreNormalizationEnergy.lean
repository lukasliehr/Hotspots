import HotSpots.Core.Normalization.CoreNormalizedTail
import HotSpots.Core.Normalization.CoreProductEnergy
import HotSpots.Core.Normalization.CoreProductMass

/-! Exponentially small actual energy defect in the reference product measure. -/
noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 800000
open MeasureTheory Set Filter Metric ProbabilityTheory
open scoped Topology ContDiff
namespace HotSpots.CoreNormalization
open Cylinder WeightedSobolev CoreParameter CoreCold

def referenceWeight (D : ℝ) {n : ℕ} (hn : 0 < n) :
    Weight (domain 4 (ball (0 : Space n) (2 * Real.sqrt n))) :=
  CoreProduct.weight IntervalBaseline.length_pos (D / n) hn (ProductGaussian.core_radius_pos hn)

def referencePair {ψ : ℝ → ℝ} {D b : ℝ} (hD : 0 ≤ D) (hψ : ContDiff ℝ 1 ψ)
    (hb : 2 ≤ b) (β : ℝ) {n : ℕ} (hn : 0 < n) (u : NormalizedCore hD hψ hb β hn) :
    mixedSpace IntervalBaseline.length_pos isOpen_ball isBounded_ball (convex_ball _ _)
      (nonempty_ball.mpr (ProductGaussian.core_radius_pos hn)) (referenceWeight D hn) :=
  changeMixedWeight IntervalBaseline.length_pos isOpen_ball isBounded_ball (convex_ball _ _)
    (nonempty_ball.mpr (ProductGaussian.core_radius_pos hn)) (coreWeight hD hψ hb β n)
    (referenceWeight D hn) u.pair

def energyDefect {ψ : ℝ → ℝ} {D b : ℝ} (hD : 0 ≤ D) (hψ : ContDiff ℝ 1 ψ)
    (hb : 2 ≤ b) (β : ℝ) {n : ℕ} (hn : 0 < n) (u : NormalizedCore hD hψ hb β hn) : ℝ :=
  energy (referenceWeight D hn) (referencePair hD hψ hb β hn u).val (referencePair hD hψ hb β hn u).val -
    CoreMixed.baselineSequence D n * ‖scalarMap (referenceWeight D hn) (referencePair hD hψ hb β hn u).val‖ ^ 2

theorem energyDefect_bound {ψ : ℝ → ℝ} {D b : ℝ} (hD : 0 ≤ D) (hψ : ContDiff ℝ 1 ψ)
    (hb : 2 ≤ b) (β : ℝ) {n : ℕ} (hn : 0 < n) (u : NormalizedCore hD hψ hb β hn)
    (hbase : CoreMixed.baselineSequence D n ≤ CoreMixed.coreValue hD hψ hb β n)
    (hgradient : ∀ᵐ z ∂(coreWeight hD hψ hb β n).measure,
      ‖gradientMap (coreWeight hD hψ hb β n) u.pair.val z‖ ≤ Real.exp 1) :
    energyDefect hD hψ hb β hn u ≤ Real.exp 1 ^ 2 * CoreMass.exceptionalMass ψ β b n +
      (CoreMixed.coreValue hD hψ hb β n - CoreMixed.baselineSequence D n) := by
  let W := coreWeight hD hψ hb β n
  have hev : 0 ≤ CoreMixed.coreValue hD hψ hb β n := by
    rw [coreValue_eq_mixed hD hψ hb β hn]
    exact (mixed_ground_positive IntervalBaseline.length_pos isOpen_ball isBounded_ball
      (convex_ball _ _) (nonempty_ball.mpr (ProductGaussian.core_radius_pos hn)) W).le
  have hub := normalizedCore_bounds hD hψ hb β hn u
  have hscalar : ∀ᵐ z ∂W.measure, ‖scalarMap W u.pair.val z‖ ≤ 1 := by
    filter_upwards [u.representative, W.ae_iff.mpr (ae_restrict_mem (domain_open isOpen_ball).measurableSet)]
      with z hz hzk
    rw [hz, Real.norm_eq_abs, abs_of_nonneg (hub z (subset_closure hzk)).1]
    exact (hub z (subset_closure hzk)).2
  have henergy : energy W u.pair.val u.pair.val =
      CoreMixed.coreValue hD hψ hb β n * ‖scalarMap W u.pair.val‖ ^ 2 := by
    rw [← real_inner_self_eq_norm_sq]
    exact u.eigen u.pair
  have haC : Continuous (CoreMixed.parameterFamily ψ β b n) :=
    (CoreParameter.contDiff hψ β GaussianStatistics.baselineExcess b).continuous
  have hh := CoreProduct.graph_energy_defect IntervalBaseline.length_pos (D / n) hn
    (ProductGaussian.core_radius_pos hn) W haC
    (fun y _ => (CoreMixed.parameterFamily_range ψ β hb n y).1)
    (coreWeight_density hD hψ hb β n) u.pair.val (Real.exp_pos 1).le hev hbase henergy hscalar hgradient
  dsimp only at hh
  rw [CoreProduct.exceptional_mass IntervalBaseline.length_pos (D / n) hn
    (ProductGaussian.core_radius_pos hn) haC] at hh
  have hmass : CoreMixed.exceptionalProbability n hn (ProductGaussian.core_radius_pos hn)
      (CoreMixed.parameterFamily ψ β b n) = CoreMass.exceptionalMass ψ β b n := by
    rw [← CoreMixed.parameterFamily_mass ψ β b hn, CoreMixed.sequenceMass, dif_pos hn]
  rw [hmass] at hh
  exact hh

theorem energyDefect_exponential {ψ : ℝ → ℝ} (hsmooth : ContDiff ℝ ∞ ψ)
    (hcompact : HasCompactSupport ψ) {β : ℝ} (hβ : 0 < β)
    (hneg : (∫ r, ψ r ∂gaussianReal 0 (1 / 2)) ≤ -β)
    {b D : ℝ} (hb : 2 ≤ b) (hD : 0 < D)
    (hconv : (K₁ ψ β GaussianStatistics.baselineExcess b) ^ 2 / 2 < D) :
    ∃ C c : ℝ, 0 < C ∧ 0 < c ∧ ∀ᶠ n : ℕ in atTop, ∀ hn : 0 < n,
      ∀ u : NormalizedCore hD.le (hsmooth.of_le (by simp)) hb β hn,
        energyDefect hD.le (hsmooth.of_le (by simp)) hb β hn u ≤ C * Real.exp (-c * n) := by
  have hψ : ContDiff ℝ 1 ψ := hsmooth.of_le (by simp)
  obtain ⟨C₁, c₁, hC₁, hc₁, hmass, _, _⟩ := CoreMass.exists_constants hψ.continuous hcompact hβ hneg b
  obtain ⟨C₂, c₂, hC₂, hc₂, herror⟩ :=
    (CoreMixed.core_asymptotics hD.le hψ hb β hcompact hβ hneg).1
  refine ⟨Real.exp 1 ^ 2 * C₁ + C₂, min c₁ c₂, by positivity, lt_min hc₁ hc₂, ?_⟩
  filter_upwards [herror, normalizedCore_eventual_bounds hsmooth hcompact hβ hneg hb hD hconv] with n herr hbounds
  intro hn u
  have hh := energyDefect_bound hD.le hψ hb β hn u (by linarith [herr.1]) (hbounds hn u).2.2
  have he₁ : Real.exp (-c₁ * n) ≤ Real.exp (-min c₁ c₂ * n) :=
    Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_right (neg_le_neg (min_le_left _ _)) (Nat.cast_nonneg n))
  have he₂ : Real.exp (-c₂ * n) ≤ Real.exp (-min c₁ c₂ * n) :=
    Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_right (neg_le_neg (min_le_right _ _)) (Nat.cast_nonneg n))
  have hm := (hmass n hn).trans (mul_le_mul_of_nonneg_left he₁ hC₁.le)
  have he := herr.2.trans (mul_le_mul_of_nonneg_left he₂ hC₂.le)
  calc
    _ ≤ Real.exp 1 ^ 2 * CoreMass.exceptionalMass ψ β b n +
        (CoreMixed.coreValue hD.le hψ hb β n - CoreMixed.baselineSequence D n) := hh
    _ ≤ Real.exp 1 ^ 2 * (C₁ * Real.exp (-min c₁ c₂ * n)) + C₂ * Real.exp (-min c₁ c₂ * n) :=
      add_le_add (mul_le_mul_of_nonneg_left hm (sq_nonneg _)) he
    _ = _ := by ring

end HotSpots.CoreNormalization
