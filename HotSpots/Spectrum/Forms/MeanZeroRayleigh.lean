import HotSpots.Core.Interval.FormGroundState

/-! Equality in a mean-zero Rayleigh bound for an arbitrary symmetric form.
No spectral decomposition or compactness is assumed. -/

noncomputable section
set_option autoImplicit false

namespace HotSpots.Variational

variable {V H : Type*} [AddCommGroup V] [Module ℝ V]
  [NormedAddCommGroup H] [InnerProductSpace ℝ H]

theorem mean_zero_rayleigh_equality
    (B : V →ₗ[ℝ] V →ₗ[ℝ] ℝ) (J : V →ₗ[ℝ] H) (m : V →ₗ[ℝ] ℝ)
    (hsym : ∀ u v, B u v = B v u) (μ : ℝ) (f : V)
    (hmin : ∀ v, m v = 0 → μ * ‖J v‖ ^ 2 ≤ B v v)
    (hmf : m f = 0) (heq : B f f = μ * ‖J f‖ ^ 2)
    (v : V) (hmv : m v = 0) : B f v = μ * inner ℝ (J f) (J v) := by
  have hpoly (t : ℝ) :
      0 ≤ (B v v - μ * inner ℝ (J v) (J v)) * (t * t) +
        (2 * (B f v - μ * inner ℝ (J f) (J v))) * t + 0 := by
    have h := hmin (f + t • v) (by simp only [map_add, map_smul, hmf, hmv,
      smul_zero, add_zero])
    rw [← real_inner_self_eq_norm_sq] at h heq
    simp only [map_add, map_smul, LinearMap.add_apply, LinearMap.smul_apply,
      smul_eq_mul, inner_add_left, inner_add_right, real_inner_smul_left,
      real_inner_smul_right, real_inner_comm (J v) (J f), hsym v f] at h ⊢
    nlinarith
  have hdisc := discrim_le_zero hpoly
  simp only [discrim, mul_zero, sub_zero] at hdisc
  nlinarith [sq_nonneg (B f v - μ * inner ℝ (J f) (J v))]

theorem rayleigh_equality_all_tests
    (B : V →ₗ[ℝ] V →ₗ[ℝ] ℝ) (J : V →ₗ[ℝ] H) (m : V →ₗ[ℝ] ℝ)
    (one : V) (hmone : m one = 1)
    (hinner : ∀ u, inner ℝ (J u) (J one) = m u)
    (hsym : ∀ u v, B u v = B v u) (hzero : ∀ u, B u one = 0)
    (μ : ℝ) (f : V)
    (hmin : ∀ v, m v = 0 → μ * ‖J v‖ ^ 2 ≤ B v v)
    (hmf : m f = 0) (heq : B f f = μ * ‖J f‖ ^ 2) :
    ∀ v, B f v = μ * inner ℝ (J f) (J v) := by
  intro v
  have hm : m (v - m v • one) = 0 := by
    simp only [map_sub, map_smul, hmone, smul_eq_mul, mul_one, sub_self]
  have h := mean_zero_rayleigh_equality B J m hsym μ f hmin hmf heq
    (v - m v • one) hm
  simpa only [map_sub, map_smul, hzero, smul_zero, sub_zero, inner_sub_right,
    real_inner_smul_right, hinner, hmf, mul_zero] using h

end HotSpots.Variational
