import HotSpots.Sobolev.Compactness.ConvexNash
import HotSpots.Heat.Ultracontractivity.NashHeatScalar
import HotSpots.Heat.Semigroup.HeatEnergyDerivative

/-! L1-to-L2 smoothing from Nash on the genuine form lift of the spectral heat operator. -/

noncomputable section
set_option autoImplicit false
open Set Filter MeasureTheory
open scoped Topology NNReal

namespace HotSpots.Variational

variable {V α : Type*}
  [NormedAddCommGroup V] [InnerProductSpace ℝ V] [CompleteSpace V]
  [MeasurableSpace α] {μ : Measure α} [IsFiniteMeasure μ]
variable (J : V →L[ℝ] Lp ℝ 2 μ) (s : CompactSpectrum.OrderedData (resolvent J))
  (hJ : ‖J‖ ≤ 1) (hi : Function.Injective J)

omit [CompleteSpace V] [IsFiniteMeasure μ] in
theorem energy_add_scalar_norm_sq (u : V) : energy J u u + ‖J u‖ ^ 2 = ‖u‖ ^ 2 := by
  unfold energy
  rw [real_inner_self_eq_norm_sq, real_inner_self_eq_norm_sq]
  ring

include hi in
theorem heat_one_two_of_nash {a C : ℝ} (ha : 0 < a) (hC : 0 < C)
    (hN : ∀ u : V, (‖J u‖ ^ 2) ^ (1 + a) ≤
      C * (energy J u u + ‖J u‖ ^ 2) * (∫ x, ‖J u x‖ ∂μ) ^ (2 * a))
    (hL1 : ∀ t : ℝ≥0, ∀ f : Lp ℝ 2 μ,
      (∫ x, ‖heatOperator J s hJ t f x‖ ∂μ) ≤ ∫ x, ‖f x‖ ∂μ)
    (t : ℝ≥0) (ht : 0 < t) (f : Lp ℝ 2 μ) :
    ‖heatOperator J s hJ t f‖ ≤ (C / (2 * a)) ^ (1 / (2 * a)) *
      Real.exp (t : ℝ) * (t : ℝ) ^ (-1 / (2 * a)) * ∫ x, ‖f x‖ ∂μ := by
  by_cases hf : f = 0
  · rw [hf, map_zero, norm_zero]
    exact mul_nonneg (by positivity) (integral_nonneg (fun x => norm_nonneg ((0 : Lp ℝ 2 μ) x)))
  let H : ℝ := ∫ x, ‖f x‖ ∂μ
  have hH : 0 < H := Nash.integral_norm_pos f hf
  let y : ℝ → ℝ := fun r => Real.exp (-2 * r) * ‖heatOperator J s hJ r.toNNReal f‖ ^ 2
  have hyder (r : ℝ) (hr : 0 < r) :
      HasDerivAt y (-2 * Real.exp (-2 * r) *
        (energy J (heatLift J s hJ hi ⟨r, hr.le⟩ hr f) (heatLift J s hJ hi ⟨r, hr.le⟩ hr f) +
          ‖heatOperator J s hJ ⟨r, hr.le⟩ f‖ ^ 2)) r := by
    convert heat_energy_derivative J s hJ hi 1 zero_le_one ⟨r, hr.le⟩ hr f using 1 <;>
      first | rfl | (simp only [y, mul_one, one_mul] <;> rfl)
  have hdiff (r : ℝ) (hr : 0 < r) : deriv y r ≤ -(2 / (C * H ^ (2 * a))) * y r ^ (1 + a) := by
    let τ : ℝ≥0 := ⟨r, hr.le⟩
    let v : V := heatLift J s hJ hi τ hr f
    have hv : J v = heatOperator J s hJ τ f := heatLift_scalar J s hJ hi τ hr f
    have htotal : 0 ≤ energy J v v + ‖heatOperator J s hJ τ f‖ ^ 2 := by
      rw [← hv, energy_add_scalar_norm_sq]
      exact sq_nonneg ‖v‖
    have hN' := hN v
    rw [hv] at hN'
    have hHpow : (∫ x, ‖heatOperator J s hJ τ f x‖ ∂μ) ^ (2 * a) ≤ H ^ (2 * a) :=
      Real.rpow_le_rpow (integral_nonneg (fun x => norm_nonneg _)) (hL1 τ f) (by positivity)
    have hnash := hN'.trans (mul_le_mul_of_nonneg_left hHpow (mul_nonneg hC.le htotal))
    have hb := Nash.damped_nash ha hC hH hr.le (sq_nonneg ‖heatOperator J s hJ τ f‖) hnash
    have hy : y r = Real.exp (-2 * r) * ‖heatOperator J s hJ τ f‖ ^ 2 := by
      dsimp [y, τ]
      rw [Real.toNNReal_of_nonneg hr.le]
      rfl
    rw [hy, (hyder r hr).deriv]
    change -2 * Real.exp (-2 * r) * (energy J v v + ‖heatOperator J s hJ τ f‖ ^ 2) ≤ _
    linarith only [hb]
  have hdecay := Nash.decay (by positivity : 0 < 2 / (C * H ^ (2 * a))) ha
    (fun r _ => mul_nonneg (Real.exp_pos _).le (sq_nonneg _))
    (fun r hr => (hyder r hr).differentiableAt) hdiff (show 0 < (t : ℝ) from ht)
  have hdecay' : Real.exp (-2 * (t : ℝ)) * ‖heatOperator J s hJ t f‖ ^ 2 ≤
      (a * (2 / (C * H ^ (2 * a))) * (t : ℝ)) ^ (-1 / a) := by
    simpa only [y, Real.toNNReal_coe] using hdecay
  exact Nash.norm_of_damped_decay ha hC hH ht (norm_nonneg _) hdecay'

end HotSpots.Variational
