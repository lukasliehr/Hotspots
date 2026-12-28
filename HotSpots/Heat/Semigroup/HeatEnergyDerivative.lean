import HotSpots.Heat.Semigroup.HeatSquaredSeries

/-! The positive-time derivative of the squared heat norm, including an
exponential shift, in the energy of the unique actual form lift. -/

noncomputable section
set_option autoImplicit false
open Set Filter
open scoped Topology NNReal

namespace HotSpots.Variational

variable {V H : Type*}
  [NormedAddCommGroup V] [InnerProductSpace ℝ V] [CompleteSpace V]
  [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]
variable (J : V →L[ℝ] H) (s : CompactSpectrum.OrderedData (resolvent J))
  (hJ : ‖J‖ ≤ 1) (hi : Function.Injective J)

theorem heat_energy_derivative (η : ℝ) (hη : 0 ≤ η) (t : ℝ≥0) (ht : 0 < t) (f : H) :
    HasDerivAt (fun r : ℝ => Real.exp (-2 * η * r) * ‖heatOperator J s hJ r.toNNReal f‖ ^ 2)
      (-2 * Real.exp (-2 * η * t) *
        (energy J (heatLift J s hJ hi t ht f) (heatLift J s hJ hi t ht f) +
          η * ‖heatOperator J s hJ t f‖ ^ 2)) (t : ℝ) := by
  let a : ℕ → ℝ := fun i => (inner ℝ f (s.basis i)) ^ 2
  have ha : Summable a := by
    simpa only [a, real_inner_comm f (s.basis _), ← pow_two] using s.basis.summable_inner_mul_inner f f
  have hd := Spectral.hasDerivAt_exponential_series (fun i => formValue J s i + η) a
    (fun i => add_nonneg (formValue_nonneg J s hJ i) hη) (fun i => sq_nonneg _) ha
    (show 0 < (t : ℝ) from ht)
  have hsum := (shifted_heat_energy_series J s hJ hi η t ht f).tsum_eq
  dsimp only [a] at hd
  rw [hsum] at hd
  have he : (fun r : ℝ => Real.exp (-2 * η * r) * ‖heatOperator J s hJ r.toNNReal f‖ ^ 2) =ᶠ[𝓝 (t : ℝ)]
      (fun r : ℝ => ∑' i, Real.exp (-2 * (formValue J s i + η) * r) * (inner ℝ f (s.basis i)) ^ 2) := by
    filter_upwards [eventually_gt_nhds (show 0 < (t : ℝ) from ht)] with r hr
    have hs' := Spectral.shifted_heat_norm_sq_series s.basis (formValue J s)
      (formValue_nonneg J s hJ) η r.toNNReal f
    rw [Real.coe_toNNReal r hr.le] at hs'
    exact hs'.tsum_eq.symm
  simpa only [mul_assoc] using hd.congr_of_eventuallyEq he

theorem heat_norm_sq_derivative (t : ℝ≥0) (ht : 0 < t) (f : H) :
    HasDerivAt (fun r : ℝ => ‖heatOperator J s hJ r.toNNReal f‖ ^ 2)
      (-2 * energy J (heatLift J s hJ hi t ht f) (heatLift J s hJ hi t ht f)) (t : ℝ) := by
  simpa only [mul_zero, zero_mul, Real.exp_zero, one_mul, mul_one, add_zero] using
    heat_energy_derivative J s hJ hi 0 le_rfl t ht f

include hi in
theorem heat_shifted_norm_sq_differentiableOn (η : ℝ) (hη : 0 ≤ η) (f : H) :
    DifferentiableOn ℝ (fun r : ℝ => Real.exp (-2 * η * r) * ‖heatOperator J s hJ r.toNNReal f‖ ^ 2) (Ioi 0) := by
  intro r hr
  exact (heat_energy_derivative J s hJ hi η hη ⟨r, hr.le⟩ hr f).differentiableAt.differentiableWithinAt

end HotSpots.Variational
