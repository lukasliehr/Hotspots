import HotSpots.Heat.Semigroup.FormHeat

/-! Linearity, the semigroup identity, and a total form-norm bound for
the actual positive-time heat lift. -/

noncomputable section
set_option autoImplicit false
open scoped NNReal

namespace HotSpots.Variational

variable {V H : Type*}
  [NormedAddCommGroup V] [InnerProductSpace ℝ V] [CompleteSpace V]
  [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]
variable (J : V →L[ℝ] H) (s : CompactSpectrum.OrderedData (resolvent J))
  (hJ : ‖J‖ ≤ 1) (hi : Function.Injective J)

theorem heatLift_add (t : ℝ≥0) (ht : 0 < t) (f g : H) :
    heatLift J s hJ hi t ht (f + g) = heatLift J s hJ hi t ht f + heatLift J s hJ hi t ht g := by
  apply hi
  simp only [map_add, heatLift_scalar]

theorem heatLift_smul (t : ℝ≥0) (ht : 0 < t) (r : ℝ) (f : H) :
    heatLift J s hJ hi t ht (r • f) = r • heatLift J s hJ hi t ht f := by
  apply hi
  simp only [map_smul, heatLift_scalar]

theorem heatLift_semigroup (t u : ℝ≥0) (ht : 0 < t) (htu : 0 < t + u) (f : H) :
    heatLift J s hJ hi (t + u) htu f = heatLift J s hJ hi t ht (heatOperator J s hJ u f) := by
  apply hi
  rw [heatLift_scalar, heatLift_scalar, heatOperator_add]
  rfl

theorem heatLift_norm_sq_le (t : ℝ≥0) (ht : 0 < t) (f : H) :
    ‖heatLift J s hJ hi t ht f‖ ^ 2 ≤ (1 + (2 * Real.exp 1 * (t : ℝ))⁻¹) * ‖f‖ ^ 2 := by
  have he := heatLift_energy_le J s hJ hi t ht f
  have hs := heatOperator_norm_le J s hJ t f
  have hnorm : ‖heatLift J s hJ hi t ht f‖ ^ 2 =
      energy J (heatLift J s hJ hi t ht f) (heatLift J s hJ hi t ht f) +
        ‖heatOperator J s hJ t f‖ ^ 2 := by
    unfold energy
    rw [heatLift_scalar, real_inner_self_eq_norm_sq, real_inner_self_eq_norm_sq]
    ring
  rw [hnorm]
  nlinarith [sq_nonneg ‖f‖, norm_nonneg (heatOperator J s hJ t f)]

theorem heatLift_norm_le (t : ℝ≥0) (ht : 0 < t) (f : H) :
    ‖heatLift J s hJ hi t ht f‖ ≤ Real.sqrt (1 + (2 * Real.exp 1 * (t : ℝ))⁻¹) * ‖f‖ := by
  apply (sq_le_sq₀ (norm_nonneg _) (by positivity)).mp
  rw [mul_pow, Real.sq_sqrt (by positivity)]
  exact heatLift_norm_sq_le J s hJ hi t ht f

end HotSpots.Variational
