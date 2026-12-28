import HotSpots.Heat.Semigroup.FormEulerLimit
import HotSpots.Heat.Approximation.UniformEulerError

/-! A common operator error for every actual compact variational form. -/
noncomputable section
set_option autoImplicit false

namespace HotSpots.Variational

open Filter
open scoped Topology NNReal

variable {V H : Type*}
  [NormedAddCommGroup V] [InnerProductSpace ℝ V] [CompleteSpace V]
  [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]

variable (J : V →L[ℝ] H) (s : CompactSpectrum.OrderedData (resolvent J)) (hJ : ‖J‖ ≤ 1)

/-- Parseval with the scalar supremum error, uniform across all form spectra. -/
theorem eulerApprox_uniform_bound (t : ℝ≥0) (ht : 0 < t) (n : ℕ) (f : H) :
    ‖eulerApprox J hJ t ht n f - heatOperator J s hJ t f‖ ≤
      Spectral.eulerError n * ‖f‖ := by
  let a (i : ℕ) := Spectral.eulerFactor (formValue J s i) t n -
    Spectral.heatFactor (formValue J s i) t
  have ha (i : ℕ) : |a i| ≤ Spectral.eulerError n :=
    Spectral.eulerFactor_error_le (formValue_nonneg J s hJ i) t n
  have he : eulerApprox J hJ t ht n f - heatOperator J s hJ t f =
      Spectral.diagonal a (Spectral.eulerError n) (Spectral.eulerError_nonneg n) ha s.basis f := by
    apply Spectral.basis_ext s.basis
    intro i
    rw [inner_sub_left, eulerApprox_inner, heatOperator_inner, Spectral.diagonal_inner]
    exact (sub_mul _ _ _).symm
  rw [he]
  exact Spectral.diagonal_norm_le a (Spectral.eulerError n)
    (Spectral.eulerError_nonneg n) ha s.basis f

/-- Literal N-step iterates, for every N >= 1. -/
theorem stepResolvent_uniform_euler (t : ℝ≥0) (ht : 0 < t) (N : ℕ) (hN : 1 ≤ N) (f : H) :
    ‖(stepResolvent J hJ ((t : ℝ) / N) (div_pos ht (by exact_mod_cast (show 0 < N by omega))))^[N] f -
        heatOperator J s hJ t f‖ ≤ Spectral.eulerError (N - 1) * ‖f‖ := by
  obtain ⟨n, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (show N ≠ 0 by omega)
  simpa only [Nat.succ_eq_add_one, Nat.add_sub_cancel, eulerApprox,
    Nat.cast_add, Nat.cast_one] using
    eulerApprox_uniform_bound J s hJ t ht n f

end HotSpots.Variational
