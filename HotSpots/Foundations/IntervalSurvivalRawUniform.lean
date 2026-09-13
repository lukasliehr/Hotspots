import HotSpots.Foundations.IntervalSurvivalUniform
import HotSpots.Foundations.IntervalSurvivalMonotone

/-! Uniform ground-rate bounds for the original unnormalized interval density. -/
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 800000
set_option backward.isDefEq.respectTransparency false
open MeasureTheory Set Filter
open scoped NNReal
namespace HotSpots.IntervalPerturbation
open HotSpots.Interval WeightedSobolev RealLine

theorem uniform_survival_raw_bound {A a : ℝ} (hA : 0 < A) (ha : 0 ≤ a) :
    ∃ ε₀ C : ℝ, 0 < ε₀ ∧ 0 < C ∧ ∀ ε ∈ Icc 0 ε₀,
      ∀ t : ℝ≥0, ∀ ht : 1 ≤ t, ∀ x ∈ Icc 0 A,
        Real.exp (mixedValue hA a ε 0 * (t : ℝ)) *
          survivalValue hA (boundedDensity hA a ε) t (heatTimePos t ht) x ≤ C := by
  obtain ⟨ε₀, L, γ, hε₀, _, hγ, hspec⟩ := uniform_mixed_gap hA a
  let c := Real.exp (-a * A - ε₀ * A ^ 2)
  have hc : 0 < c := Real.exp_pos _
  let C := (smoothingConstant A c 1 * Real.exp (L + γ)) * Real.sqrt A
  have hC : 0 < C := mul_pos (mul_pos (smoothingConstant_pos hA hc 1) (Real.exp_pos _))
    (Real.sqrt_pos.mpr hA)
  refine ⟨ε₀, C, hε₀, hC, ?_⟩
  intro ε hε t ht x hx
  let W := boundedDensity hA a ε
  let f : ScalarL2 W := FiniteMean.oneL2 W.measure
  have hd : ∀ᵐ y ∂volume.restrict (domain A), c ≤ (W.density y : ℝ) := by
    filter_upwards [continuousWeight_density hA (density a ε)
      (density_smooth a ε).continuous.continuousOn (fun x _ => density_pos a ε x),
      ae_restrict_mem (domain_open A).measurableSet] with y hy hyD
    exact (density_lower ha hε (Ioo_subset_Icc_self hyD)).trans_eq hy.symm
  have hf : ‖f‖ ≤ Real.sqrt A := by
    apply (sq_le_sq₀ (norm_nonneg _) (Real.sqrt_nonneg _)).mp
    rw [Real.sq_sqrt hA.le]
    exact (FiniteMean.oneL2_norm_sq W.measure).le.trans (boundedDensity_mass_le hA ha hε.1)
  have hh := (mixedHeatValue_uniform_bounds hA W hc hd (hspec ε hε).1 (hspec ε hε).2
    hγ.le t ht f hx).2
  have hh' : survivalValue hA W t (heatTimePos t ht) x ≤
      C * Real.exp (-mixedValue hA a ε 0 * (t : ℝ)) := by
    apply (le_abs_self _).trans
    change ‖mixedHeatValue hA W t (heatTimePos t ht) f x‖ ≤ _
    apply hh.trans
    have hn := mul_le_mul_of_nonneg_left hf
      (show 0 ≤ (smoothingConstant A c 1 * Real.exp (L + γ)) *
        Real.exp (-mixedValue hA a ε 0 * (t : ℝ)) from
        mul_nonneg (mul_nonneg (smoothingConstant_nonneg A c 1) (Real.exp_pos _).le) (Real.exp_pos _).le)
    convert hn using 1 <;> first | rfl | (dsimp [C]; ring)
  apply (mul_le_mul_of_nonneg_left hh' (Real.exp_pos _).le).trans_eq
  rw [mul_left_comm, ← Real.exp_add]
  simp only [neg_mul, add_neg_cancel, Real.exp_zero, mul_one]

end HotSpots.IntervalPerturbation
