import HotSpots.Heat.Semigroup.StepResolvent
import HotSpots.Heat.Semigroup.FormHeat
import HotSpots.Heat.Semigroup.SpectralMultiplierLimit
import HotSpots.Heat.Semigroup.EulerFactors

/-! The Euler approximation uses the constructed variational resolvent.
Its strong limit is the already constructed spectral heat operator. -/

noncomputable section
set_option autoImplicit false

namespace HotSpots.Variational

open Filter
open scoped Topology NNReal

variable {V H : Type*}
  [NormedAddCommGroup V] [InnerProductSpace ℝ V] [CompleteSpace V]
  [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]

variable (J : V →L[ℝ] H) (s : CompactSpectrum.OrderedData (resolvent J)) (hJ : ‖J‖ ≤ 1)

theorem stepResolvent_basis_inner (r : ℝ) (hr : 0 < r) (f : H) (i : ℕ) :
    inner ℝ (stepResolvent J hJ r hr f) (s.basis i) =
      (1 + r * formValue J s i)⁻¹ * inner ℝ f (s.basis i) := by
  have h := stepResolvent_eigen_coefficient J hJ r hr (formVector_eigen J s i) f
  rwa [formVector_scalar] at h

theorem stepResolvent_iterate_inner (r : ℝ) (hr : 0 < r) (n : ℕ) (f : H) (i : ℕ) :
    inner ℝ ((stepResolvent J hJ r hr)^[n] f) (s.basis i) =
      ((1 + r * formValue J s i)⁻¹) ^ n * inner ℝ f (s.basis i) := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [Function.iterate_succ_apply', stepResolvent_basis_inner, ih, pow_succ]
    ring

def eulerApprox (t : ℝ≥0) (ht : 0 < t) (n : ℕ) (f : H) : H :=
  (stepResolvent J hJ ((t : ℝ) / (n + 1)) (div_pos ht (by positivity)))^[n + 1] f

theorem eulerApprox_inner (t : ℝ≥0) (ht : 0 < t) (n : ℕ) (f : H) (i : ℕ) :
    inner ℝ (eulerApprox J hJ t ht n f) (s.basis i) =
      Spectral.eulerFactor (formValue J s i) t n * inner ℝ f (s.basis i) :=
  stepResolvent_iterate_inner J s hJ _ _ _ _ _

theorem eulerApprox_tendsto (t : ℝ≥0) (ht : 0 < t) (f : H) :
    Tendsto (fun n => eulerApprox J hJ t ht n f) atTop (𝓝 (heatOperator J s hJ t f)) := by
  apply Spectral.multiplier_tendsto s.basis f
    (fun n => eulerApprox J hJ t ht n f) (heatOperator J s hJ t f)
    (fun n i => Spectral.eulerFactor (formValue J s i) t n)
    (fun i => Spectral.heatFactor (formValue J s i) t) atTop
  · exact fun n i => eulerApprox_inner J s hJ t ht n f i
  · exact fun i => heatOperator_inner J s hJ t f i
  · exact fun n i => Spectral.eulerFactor_abs_le_one (formValue_nonneg J s hJ i) t n
  · exact fun i => Spectral.heatFactor_abs_le_one (formValue_nonneg J s hJ i) t
  · exact fun i => Spectral.eulerFactor_tendsto (formValue J s i) t

end HotSpots.Variational
