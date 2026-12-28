import HotSpots.Spectrum.GroundState.PositiveWeakChain

/-! The tested logarithmic energy inequality, with all integrability obligations. -/

noncomputable section
set_option autoImplicit false
open MeasureTheory Set Filter
open scoped ContDiff

namespace HotSpots.LogEnergy

theorem integrable_inner_of_memLp {α E : Type*} [MeasurableSpace α]
    [NormedAddCommGroup E] [InnerProductSpace ℝ E] {μ : Measure α} {X Y : α → E}
    (hX : MemLp X 2 μ) (hY : MemLp Y 2 μ) : Integrable (fun x => inner ℝ (X x) (Y x)) μ :=
  (hX.norm.integrable_mul hY.norm).mono' (hX.1.inner hY.1)
    (Eventually.of_forall fun x => norm_inner_le_norm (X x) (Y x))

theorem energy_test_identity {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    (a b : ℝ) (G H : E) :
    inner ℝ G ((2 * a * b) • H - (a ^ 2 * b ^ 2) • G) =
      2 * inner ℝ ((a * b) • G) H - ‖(a * b) • G‖ ^ 2 := by
  rw [inner_sub_right, real_inner_smul_right, real_inner_smul_right,
    real_inner_smul_left, real_inner_self_eq_norm_sq, norm_smul, Real.norm_eq_abs,
    mul_pow, sq_abs]
  ring

theorem integral_energy_bound {α E : Type*} [MeasurableSpace α]
    [NormedAddCommGroup E] [InnerProductSpace ℝ E] {μ : Measure α} {X Y : α → E}
    (hX : MemLp X 2 μ) (hY : MemLp Y 2 μ)
    (h : 0 ≤ ∫ x, (2 * inner ℝ (X x) (Y x) - ‖X x‖ ^ 2) ∂μ) :
    (∫ x, ‖X x‖ ^ 2 ∂μ) ≤ 4 * ∫ x, ‖Y x‖ ^ 2 ∂μ := by
  have hi := integrable_inner_of_memLp hX hY
  have hX2 := hX.norm.integrable_sq
  have hY2 := hY.norm.integrable_sq
  have hpoint (x : α) : 2 * inner ℝ (X x) (Y x) ≤ (1 / 2 : ℝ) * ‖X x‖ ^ 2 + 2 * ‖Y x‖ ^ 2 := by
    nlinarith [real_inner_le_norm (X x) (Y x), sq_nonneg (‖X x‖ - 2 * ‖Y x‖)]
  have hb := integral_mono (hi.const_mul 2) ((hX2.const_mul (1 / 2)).add (hY2.const_mul 2)) hpoint
  simp only [Pi.add_apply] at hb
  rw [integral_const_mul, integral_add (hX2.const_mul (1 / 2)) (hY2.const_mul 2),
    integral_const_mul, integral_const_mul] at hb
  rw [integral_sub (hi.const_mul 2) hX2, integral_const_mul] at h
  linarith

variable {d : ℕ} {K : Set (Space d)}
  (W : WeightedSobolev.Weight K) (ho : IsOpen K) (hb : Bornology.IsBounded K)
  (hc : Convex ℝ K) (hn : K.Nonempty) {f : Space d → ℝ} {G : Space d → Space d}
  (hf : HasH1Gradient K f G) (hp : ∀ᵐ x ∂W.measure, 0 ≤ f x) {ν : ℝ} (hν : 0 ≤ ν)
  (heigen : ∀ (v : Space d → ℝ) (H : Space d → Space d), HasH1Gradient K v H →
    HasCompactSupport v → tsupport v ⊆ K →
      (∫ x, inner ℝ (G x) (H x) ∂W.measure) = ν * ∫ x, f x * v x ∂W.measure)
  {η : Space d → ℝ} (hη : ContDiff ℝ ∞ η) (hηc : HasCompactSupport η) (hs : tsupport η ⊆ K)
  {ε : ℝ} (hε : 0 < ε)

include ho hb hc hn hf hp hν heigen hη hηc hs hε in
theorem localized_scaled_norm_bound :
    (∫ x, ‖(η x * (f x + ε)⁻¹) • G x‖ ^ 2 ∂W.measure) ≤
      4 * ∫ x, ‖gradient η x‖ ^ 2 ∂W.measure := by
  obtain ⟨C, hC⟩ := hηc.exists_bound_of_continuous hη.continuous
  obtain ⟨D, hD⟩ := (compactSupport_gradient hηc).exists_bound_of_continuous
    (continuous_gradient (hη.of_le (by simp)))
  have hηb : ∀ᵐ x ∂volume.restrict K, ‖η x‖ ≤ C := Eventually.of_forall hC
  have hηd : ∀ᵐ x ∂volume.restrict K, ‖gradient η x‖ ≤ D := Eventually.of_forall hD
  have hlog := hf.log_nonneg ho hb hc hn (W.ae_iff.mp hp) hε
  have htest := hf.localized_reciprocal ho hb hc hn (W.ae_iff.mp hp) hε hη hηb hηd
  have hsupport := smooth_mul_compact_support (f := fun x => η x * (f x + ε)⁻¹) hηc hs
  have heq : (fun x => η x * (η x * (f x + ε)⁻¹)) = (fun x => η x ^ 2 * (f x + ε)⁻¹) := by
    funext x
    ring
  rw [heq] at hsupport
  have hweak := heigen _ _ htest hsupport.1 hsupport.2
  have hX : MemLp (fun x => (η x * (f x + ε)⁻¹) • G x) 2 W.measure := by
    apply W.memLp_iff.mpr
    simpa only [smul_smul] using L2Composition.bounded_smul_memLp
      hη.continuous.aestronglyMeasurable hlog.2.1 hηb
  have hY : MemLp (gradient η) 2 W.measure := W.memLp_iff.mpr (hasH1Gradient_test hη hηc).2.1
  apply integral_energy_bound hX hY
  have hid : (∫ x, inner ℝ (G x) ((2 * η x * (f x + ε)⁻¹) • gradient η x -
      (η x ^ 2 * ((f x + ε)⁻¹) ^ 2) • G x) ∂W.measure) =
      ∫ x, (2 * inner ℝ ((η x * (f x + ε)⁻¹) • G x) (gradient η x) -
        ‖(η x * (f x + ε)⁻¹) • G x‖ ^ 2) ∂W.measure := by
    apply integral_congr_ae
    exact Eventually.of_forall fun x => energy_test_identity (η x) (f x + ε)⁻¹ (G x) (gradient η x)
  rw [← hid, hweak]
  apply mul_nonneg hν
  apply integral_nonneg_of_ae
  filter_upwards [hp] with x hx
  positivity

include ho hb hc hn hf hp hν heigen hη hηc hs hε in
theorem localized_log_energy_bound :
    (∫ x, η x ^ 2 * ‖G x‖ ^ 2 / (f x + ε) ^ 2 ∂W.measure) ≤
      4 * ∫ x, ‖gradient η x‖ ^ 2 ∂W.measure := by
  have he : (fun x => η x ^ 2 * ‖G x‖ ^ 2 / (f x + ε) ^ 2) =
      (fun x => ‖(η x * (f x + ε)⁻¹) • G x‖ ^ 2) := by
    funext x
    rw [norm_smul, Real.norm_eq_abs, mul_pow, sq_abs]
    simp only [mul_pow, inv_pow, div_eq_mul_inv]
    ring
  rw [he]
  exact localized_scaled_norm_bound W ho hb hc hn hf hp hν heigen hη hηc hs hε

end HotSpots.LogEnergy
