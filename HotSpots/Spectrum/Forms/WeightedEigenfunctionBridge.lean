import HotSpots.Sobolev.WeakGradient.WeightedEigenfunction
import HotSpots.Spectrum.Forms.WeightedResolvent

/-! Exact correspondence of weighted weak eigenfunctions and the constructed form. -/

noncomputable section
set_option autoImplicit false
open MeasureTheory Set

namespace HotSpots.WeightedSobolev

variable {d : ℕ} {K : Set (Space d)}

theorem scalar_inner_integral (w : Weight K) (f g : ScalarL2 w) :
    inner ℝ f g = ∫ x, f x * g x ∂w.measure := by
  simp [L2.inner_def, RCLike.inner_apply, mul_comm]

theorem scalar_square_pos_iff (w : Weight K) (f : ScalarL2 w) :
    (0 < ∫ x, (f x) ^ 2 ∂w.measure) ↔ f ≠ 0 := by
  have hi : (∫ x, (f x) ^ 2 ∂w.measure) = ‖f‖ ^ 2 := by
    simp only [pow_two, ← scalar_inner_integral w]
    exact real_inner_self_eq_norm_mul_norm f
  rw [hi]
  constructor
  · intro h hz
    simp [hz] at h
  · intro h
    exact sq_pos_of_pos (norm_pos_iff.mpr h)

abbrev IsFormEigenfunction (w : Weight K) (μ : ℝ) (u : graph w) : Prop :=
  Variational.IsEigenfunction (scalarMap w) μ u

theorem isEigenfunction_iff (w : Weight K) {μ : ℝ} {f : Space d → ℝ} :
    Weighted.IsEigenfunction w μ f ↔
      ∃ u : graph w, IsFormEigenfunction w μ u ∧ scalarMap w u =ᵐ[w.measure] f := by
  constructor
  · rintro ⟨hpos, G, hG, heq⟩
    let u : graph w := ofHasH1Gradient w hG
    have hu : scalarMap w u =ᵐ[w.measure] f := scalar_ofHasH1Gradient w hG
    have hDu : gradientMap w u =ᵐ[w.measure] G := gradient_ofHasH1Gradient w hG
    refine ⟨u, ⟨?_, ?_⟩, hu⟩
    · apply (scalar_square_pos_iff w _).mp
      have hi : (∫ x, (scalarMap w u x) ^ 2 ∂w.measure) =
          ∫ x, (f x) ^ 2 ∂w.measure := by
        apply integral_congr_ae
        filter_upwards [hu] with x hx
        rw [hx]
      rwa [hi]
    · intro v
      rw [variational_energy, energy_integral, scalar_inner_integral]
      calc
        _ = ∫ x, inner ℝ (G x) (gradientMap w v x) ∂w.measure := by
          apply integral_congr_ae
          filter_upwards [hDu] with x hx
          rw [hx]
        _ = μ * (∫ x, f x * scalarMap w v x ∂w.measure) :=
          heq (scalarMap w v) (gradientMap w v) (hasH1Gradient w v)
        _ = _ := by
          congr 1
          apply integral_congr_ae
          filter_upwards [hu] with x hx
          rw [hx]
  · rintro ⟨u, ⟨hne, heq⟩, hu⟩
    refine ⟨?_, gradientMap w u,
      (hasH1Gradient w u).congr (w.ae_iff.mp hu) .rfl, ?_⟩
    · have hi : (∫ x, (f x) ^ 2 ∂w.measure) =
          ∫ x, (scalarMap w u x) ^ 2 ∂w.measure := by
        apply integral_congr_ae
        filter_upwards [hu] with x hx
        rw [hx]
      rw [hi]
      exact (scalar_square_pos_iff w _).mpr hne
    · intro v Dv hv
      let z : graph w := ofHasH1Gradient w hv
      have hz : scalarMap w z =ᵐ[w.measure] v := scalar_ofHasH1Gradient w hv
      have hDz : gradientMap w z =ᵐ[w.measure] Dv := gradient_ofHasH1Gradient w hv
      calc
        _ = energy w u z := by
          rw [energy_integral]
          apply integral_congr_ae
          filter_upwards [hDz] with x hx
          rw [hx]
        _ = μ * inner ℝ (scalarMap w u) (scalarMap w z) := by
          rw [← variational_energy]
          exact heq z
        _ = _ := by
          rw [scalar_inner_integral]
          congr 1
          apply integral_congr_ae
          filter_upwards [hu, hz] with x hx hy
          rw [hx, hy]

theorem form_eigenvalue_nonneg (w : Weight K) {μ : ℝ} {u : graph w}
    (hu : IsFormEigenfunction w μ u) : 0 ≤ μ :=
  hu.eigenvalue_nonneg (by rw [variational_energy]; exact energy_nonneg w u)

theorem form_resolvent_eigenvector (w : Weight K) {μ : ℝ} {u : graph w}
    (hu : IsFormEigenfunction w μ u) :
    resolvent w (scalarMap w u) = (1 + μ)⁻¹ • scalarMap w u :=
  hu.resolvent_eigenvector (by linarith [form_eigenvalue_nonneg w hu])

end HotSpots.WeightedSobolev
