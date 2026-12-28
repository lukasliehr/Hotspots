import HotSpots.Core.Interval.IntervalHeatDecay
import HotSpots.Core.Interval.IntervalProbabilityWeight
import HotSpots.Core.Interval.IntervalEigenvaluePerturbation
import HotSpots.Core.Interval.HeatDecayConstants

/-! Uniform pointwise heat estimates for the actual probability-weighted
interval semigroups and every essentially bounded L2 datum. -/

noncomputable section
set_option autoImplicit false
open MeasureTheory Set Filter
open scoped NNReal

namespace HotSpots.Interval

open WeightedSobolev

theorem heatTimePos (t : ℝ≥0) (ht : 1 ≤ t) : 0 < t := lt_of_lt_of_le zero_lt_one ht

theorem smoothingConstant_pos {A c : ℝ} (hA : 0 < A) (hc : 0 < c) (t : ℝ≥0) :
    0 < smoothingConstant A c t := by
  unfold smoothingConstant
  positivity

theorem mixedHeatValue_uniform_bounds {A c L γ : ℝ} (hA : 0 < A) (W : Weight (domain A)) (hc : 0 < c)
    (hd : ∀ᵐ y ∂volume.restrict (domain A), c ≤ (W.density y : ℝ))
    (hL : mixedValue hA W 0 ≤ L) (hgap : γ ≤ mixedValue hA W 1 - mixedValue hA W 0) (hγ : 0 ≤ γ)
    (t : ℝ≥0) (ht : 1 ≤ t) (f : ScalarL2 W) {x : ℝ} (hx : x ∈ Icc 0 A) :
    ‖Real.exp (mixedValue hA W 0 * (t : ℝ)) * mixedHeatValue hA W t (heatTimePos t ht) f x -
        mixedProjectionValue hA W f x‖ ≤
      (smoothingConstant A c 1 * Real.exp (L + γ)) * Real.exp (-γ * (t : ℝ)) * ‖f‖ ∧
    ‖mixedHeatValue hA W t (heatTimePos t ht) f x‖ ≤
      (smoothingConstant A c 1 * Real.exp (L + γ)) * Real.exp (-mixedValue hA W 0 * (t : ℝ)) * ‖f‖ := by
  have hdecomp : (1 : ℝ≥0) + (t - 1) = t := add_tsub_cancel_of_le ht
  have hfull : ‖mixedHeatValue hA W t (heatTimePos t ht) f x‖ ≤
      smoothingConstant A c 1 * Real.exp (-mixedValue hA W 0 * ((t : ℝ) - 1)) * ‖f‖ := by
    have h := mixedHeatValue_decay hA W hc hd (t - 1) (by positivity) f hx
    simpa only [hdecomp, Spectral.heatFactor, NNReal.coe_sub ht, NNReal.coe_one] using h
  have htail : ‖mixedHeatValue hA W t (heatTimePos t ht) f x - Real.exp (-mixedValue hA W 0 * (t : ℝ)) *
      mixedProjectionValue hA W f x‖ ≤
      smoothingConstant A c 1 * Real.exp (-mixedValue hA W 1 * ((t : ℝ) - 1)) * ‖f‖ := by
    have h := mixedHeatValue_complement_decay hA W hc hd (t - 1) (by positivity) f hx
    simpa only [hdecomp, Spectral.heatFactor, NNReal.coe_sub ht, NNReal.coe_one] using h
  exact Spectral.shifted_heat_bounds (show (1 : ℝ) ≤ t from ht) hL hgap hγ
    (smoothingConstant_nonneg A c 1) (norm_nonneg f) hfull htail

end HotSpots.Interval

namespace HotSpots.IntervalPerturbation

open HotSpots.Interval WeightedSobolev

theorem probability_L2_norm_le {A : ℝ} (hA : 0 < A) (a ε : ℝ)
    (f : ScalarL2 (probabilityWeight hA a ε)) {B : ℝ} (hB : 0 ≤ B)
    (hf : ∀ᵐ y ∂(probabilityWeight hA a ε).measure, ‖f y‖ ≤ B) : ‖f‖ ≤ B := by
  simpa [measureUnivNNReal] using Lp.norm_le_of_ae_bound hB hf

theorem uniform_heat_bounds {A a : ℝ} (hA : 0 < A) (ha : 0 ≤ a) :
    ∃ ε₀ C γ : ℝ, 0 < ε₀ ∧ 0 < C ∧ 0 < γ ∧
      ∀ ε ∈ Icc 0 ε₀, ∀ t : ℝ≥0, ∀ ht : 1 ≤ t,
        ∀ f : ScalarL2 (probabilityWeight hA a ε), ∀ B : ℝ, 0 ≤ B →
          (∀ᵐ y ∂(probabilityWeight hA a ε).measure, ‖f y‖ ≤ B) →
          ∀ x ∈ Icc 0 A,
            ‖Real.exp (mixedValue hA a ε 0 * (t : ℝ)) *
                mixedHeatValue hA (probabilityWeight hA a ε) t (heatTimePos t ht) f x -
                mixedProjectionValue hA (probabilityWeight hA a ε) f x‖ ≤ C * Real.exp (-γ * (t : ℝ)) * B ∧
            ‖mixedHeatValue hA (probabilityWeight hA a ε) t (heatTimePos t ht) f x‖ ≤
              C * Real.exp (-mixedValue hA a ε 0 * (t : ℝ)) * B := by
  obtain ⟨ε₀, L, γ, hε₀, _hL, hγ, hspec⟩ := uniform_mixed_gap hA a
  let c := Real.exp (-a * A - ε₀ * A ^ 2) / A
  have hc : 0 < c := div_pos (Real.exp_pos _) hA
  let C := smoothingConstant A c 1 * Real.exp (L + γ)
  have hC : 0 < C := mul_pos (smoothingConstant_pos hA hc 1) (Real.exp_pos _)
  refine ⟨ε₀, C, γ, hε₀, hC, hγ, ?_⟩
  intro ε hε t ht f B hB hf x hx
  have hL : HotSpots.Interval.mixedValue hA (probabilityWeight hA a ε) 0 ≤ L := by
    rw [probabilityWeight_mixedValue]
    exact (hspec ε hε).1
  have hgap : γ ≤ HotSpots.Interval.mixedValue hA (probabilityWeight hA a ε) 1 -
      HotSpots.Interval.mixedValue hA (probabilityWeight hA a ε) 0 := by
    rw [probabilityWeight_mixedValue, probabilityWeight_mixedValue]
    exact (hspec ε hε).2
  have h := mixedHeatValue_uniform_bounds hA (probabilityWeight hA a ε) hc
    (probabilityWeight_density_lower hA ha hε) hL hgap hγ.le t ht f hx
  rw [probabilityWeight_mixedValue] at h
  have hn := probability_L2_norm_le hA a ε f hB hf
  exact ⟨h.1.trans (mul_le_mul_of_nonneg_left hn (mul_nonneg hC.le (Real.exp_pos _).le)),
    h.2.trans (mul_le_mul_of_nonneg_left hn (mul_nonneg hC.le (Real.exp_pos _).le))⟩

end HotSpots.IntervalPerturbation
