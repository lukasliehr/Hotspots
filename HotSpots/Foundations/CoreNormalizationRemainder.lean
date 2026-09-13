import HotSpots.Foundations.CoreNormalizationCoefficient
import HotSpots.Foundations.FormEigenRemainder
import HotSpots.Foundations.CylinderEigenRemainder

/-! The actual reference Sobolev remainder has exponentially small total energy. -/
noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 800000
open MeasureTheory Set Filter Metric ProbabilityTheory
open scoped Topology ContDiff
namespace HotSpots.CoreNormalization
open Cylinder WeightedSobolev CoreParameter CoreCold

def remainderPair {ψ : ℝ → ℝ} {D b : ℝ} (hD : 0 ≤ D) (hψ : ContDiff ℝ 1 ψ)
    (hb : 2 ≤ b) (β : ℝ) {n : ℕ} (hn : 0 < n) (u : NormalizedCore hD hψ hb β hn) :
    mixedSpace IntervalBaseline.length_pos isOpen_ball isBounded_ball (convex_ball _ _)
      (nonempty_ball.mpr (ProductGaussian.core_radius_pos hn)) (referenceWeight D hn) := by
  let g : mixedSpace IntervalBaseline.length_pos isOpen_ball isBounded_ball (convex_ball _ _)
      (nonempty_ball.mpr (ProductGaussian.core_radius_pos hn)) (referenceWeight D hn) :=
    CoreProduct.groundVector IntervalBaseline.length_pos (D / n) hn (ProductGaussian.core_radius_pos hn)
  exact referencePair hD hψ hb β hn u - coefficient hD hψ hb β hn u • g

theorem remainderPair_scalar {ψ : ℝ → ℝ} {D b : ℝ} (hD : 0 ≤ D) (hψ : ContDiff ℝ 1 ψ)
    (hb : 2 ≤ b) (β : ℝ) {n : ℕ} (hn : 0 < n) (u : NormalizedCore hD hψ hb β hn) :
    scalarMap (referenceWeight D hn) (remainderPair hD hψ hb β hn u).val =
      scalarMap (referenceWeight D hn) (referencePair hD hψ hb β hn u).val -
        coefficient hD hψ hb β hn u • profileL2 D hn := by
  simp [remainderPair, profileL2]

theorem remainderPair_energy {ψ : ℝ → ℝ} {D b : ℝ} (hD : 0 ≤ D) (hψ : ContDiff ℝ 1 ψ)
    (hb : 2 ≤ b) (β : ℝ) {n : ℕ} (hn : 0 < n) (u : NormalizedCore hD hψ hb β hn) :
    energy (referenceWeight D hn) (remainderPair hD hψ hb β hn u).val
      (remainderPair hD hψ hb β hn u).val = energyDefect hD hψ hb β hn u +
        CoreMixed.baselineSequence D n *
          ‖scalarMap (referenceWeight D hn) (remainderPair hD hψ hb β hn u).val‖ ^ 2 := by
  let W := referenceWeight D hn
  let P : Type := mixedSpace IntervalBaseline.length_pos isOpen_ball isBounded_ball (convex_ball _ _)
    (nonempty_ball.mpr (ProductGaussian.core_radius_pos hn)) W
  let g : P := CoreProduct.groundVector IntervalBaseline.length_pos (D / n) hn (ProductGaussian.core_radius_pos hn)
  have hg : ∀ v : P, energy W g.val v.val = CoreMixed.baselineSequence D n *
      inner ℝ (scalarMap W g.val) (scalarMap W v.val) := by
    intro v
    exact (mixed_variational_energy IntervalBaseline.length_pos isOpen_ball isBounded_ball
      (convex_ball _ _) (nonempty_ball.mpr (ProductGaussian.core_radius_pos hn)) W g v).symm.trans
      ((CoreProduct.groundVector_eigen IntervalBaseline.length_pos (D / n) hn
        (ProductGaussian.core_radius_pos hn)).2 v)
  have he := mixed_eigen_remainder_energy IntervalBaseline.length_pos isOpen_ball isBounded_ball
    (convex_ball _ _) (nonempty_ball.mpr (ProductGaussian.core_radius_pos hn)) W g
    (referencePair hD hψ hb β hn u) (coefficient hD hψ hb β hn u) hg
  rw [remainderPair_scalar]
  exact he

theorem remainderPair_exponential {ψ : ℝ → ℝ} (hsmooth : ContDiff ℝ ∞ ψ)
    (hcompact : HasCompactSupport ψ) {β : ℝ} (hβ : 0 < β)
    (hneg : (∫ r, ψ r ∂gaussianReal 0 (1 / 2)) ≤ -β)
    {b D : ℝ} (hb : 2 ≤ b) (hD : 0 < D)
    (hconv : (K₁ ψ β GaussianStatistics.baselineExcess b) ^ 2 / 2 < D) :
    ∃ C c : ℝ, 0 < C ∧ 0 < c ∧ ∀ᶠ n : ℕ in atTop, ∀ hn : 0 < n,
      ∀ u : NormalizedCore hD.le (hsmooth.of_le (by simp)) hb β hn,
        ‖scalarMap (referenceWeight D hn) (remainderPair hD.le (hsmooth.of_le (by simp)) hb β hn u).val‖ ^ 2 +
          energy (referenceWeight D hn) (remainderPair hD.le (hsmooth.of_le (by simp)) hb β hn u).val
            (remainderPair hD.le (hsmooth.of_le (by simp)) hb β hn u).val ≤ C * Real.exp (-c * n) := by
  have hψ : ContDiff ℝ 1 ψ := hsmooth.of_le (by simp)
  obtain ⟨C₁, c₁, hC₁, hc₁, hE⟩ := energyDefect_exponential hsmooth hcompact hβ hneg hb hD hconv
  obtain ⟨C₂, c₂, hC₂, hc₂, hP⟩ := projection_error_exponential hsmooth hcompact hβ hneg hb hD hconv
  obtain ⟨ε₀, γ, hε₀, hγ, hgap⟩ := CoreProduct.uniform_gap IntervalBaseline.length_pos
  have hlim : IntervalBaseline.eigenvalue < 2 :=
    IntervalBaseline.eigenvalue_bounds.2.trans_le (min_le_right _ _)
  refine ⟨C₁ + 3 * C₂, min c₁ c₂, by positivity, lt_min hc₁ hc₂, ?_⟩
  filter_upwards [hE, hP, (CoreMixed.baselineSequence_tendsto hD.le).eventually
    (eventually_lt_nhds hlim), (tendsto_const_div_atTop_nhds_zero_nat D).eventually
    (eventually_lt_nhds hε₀)] with n hE hP hev hε
  intro hn u
  have hdata := hgap (D / n) ⟨div_nonneg hD.le (Nat.cast_nonneg n), hε.le⟩ n hn
  have hzero : mixedValue IntervalBaseline.length_pos isOpen_ball isBounded_ball (convex_ball _ _)
      (nonempty_ball.mpr (ProductGaussian.core_radius_pos hn)) (referenceWeight D hn) 0 =
      CoreMixed.baselineSequence D n := hdata.1
  have hnext : CoreMixed.baselineSequence D n + γ ≤
      mixedValue IntervalBaseline.length_pos isOpen_ball isBounded_ball (convex_ball _ _)
      (nonempty_ball.mpr (ProductGaussian.core_radius_pos hn)) (referenceWeight D hn) 1 := hdata.2
  have hg : mixedValue IntervalBaseline.length_pos isOpen_ball isBounded_ball (convex_ball _ _)
      (nonempty_ball.mpr (ProductGaussian.core_radius_pos hn)) (referenceWeight D hn) 0 <
      mixedValue IntervalBaseline.length_pos isOpen_ball isBounded_ball (convex_ball _ _)
      (nonempty_ball.mpr (ProductGaussian.core_radius_pos hn)) (referenceWeight D hn) 1 := by
    linarith
  have hproj := projection_eq_coefficient hD.le hψ hb β hn u hzero hg
  have hnorm := hP hn u
  rw [hproj, ← remainderPair_scalar] at hnorm
  have he₁ : Real.exp (-c₁ * n) ≤ Real.exp (-min c₁ c₂ * n) :=
    Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_right (neg_le_neg (min_le_left _ _)) (Nat.cast_nonneg n))
  have he₂ : Real.exp (-c₂ * n) ≤ Real.exp (-min c₁ c₂ * n) :=
    Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_right (neg_le_neg (min_le_right _ _)) (Nat.cast_nonneg n))
  have he := (hE hn u).trans (mul_le_mul_of_nonneg_left he₁ hC₁.le)
  have hn' := hnorm.trans (mul_le_mul_of_nonneg_left he₂ hC₂.le)
  rw [remainderPair_energy]
  nlinarith [sq_nonneg (‖scalarMap (referenceWeight D hn) (remainderPair hD.le hψ hb β hn u).val‖)]

end HotSpots.CoreNormalization
