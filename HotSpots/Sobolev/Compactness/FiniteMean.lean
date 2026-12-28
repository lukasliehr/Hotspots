import HotSpots.Sobolev.Approximation.SobolevConvergence

/-! Averaging and the exact variance identity for a finite measure. -/

noncomputable section
set_option autoImplicit false
open MeasureTheory Set Filter
open scoped Topology

namespace HotSpots.FiniteMean

variable {α : Type*} [MeasurableSpace α] (μ : Measure α) [IsFiniteMeasure μ]

def mean (f : α → ℝ) : ℝ := (μ.real univ)⁻¹ * ∫ x, f x ∂μ

def oneL2 : Lp ℝ 2 μ := (memLp_const (1 : ℝ)).toLp (fun _ : α => 1)

theorem oneL2_ae : oneL2 μ =ᵐ[μ] (fun _ : α => (1 : ℝ)) := (memLp_const (1 : ℝ)).coeFn_toLp

def average : Lp ℝ 2 μ →L[ℝ] ℝ := (μ.real univ)⁻¹ • innerSL ℝ (oneL2 μ)

theorem average_apply (f : Lp ℝ 2 μ) : average μ f = mean μ f := by
  change (μ.real univ)⁻¹ * inner ℝ (oneL2 μ) f = _
  rw [L2.inner_def]
  unfold mean
  congr 1
  apply integral_congr_ae
  filter_upwards [oneL2_ae μ] with x hx
  simp [hx, RCLike.inner_apply]

omit [IsFiniteMeasure μ] in
theorem mean_congr {f g : α → ℝ} (h : f =ᵐ[μ] g) : mean μ f = mean μ g := by
  unfold mean
  rw [integral_congr_ae h]

theorem average_toLp {f : α → ℝ} (hf : MemLp f 2 μ) : average μ (hf.toLp f) = mean μ f := by
  rw [average_apply]
  exact mean_congr μ hf.coeFn_toLp

def center : Lp ℝ 2 μ →L[ℝ] Lp ℝ 2 μ :=
  ContinuousLinearMap.id ℝ _ - (average μ).smulRight (oneL2 μ)

theorem center_toLp_ae {f : α → ℝ} (hf : MemLp f 2 μ) :
    center μ (hf.toLp f) =ᵐ[μ] (fun x => f x - mean μ f) := by
  change hf.toLp f - average μ (hf.toLp f) • oneL2 μ =ᵐ[μ] _
  filter_upwards [Lp.coeFn_sub (hf.toLp f) (average μ (hf.toLp f) • oneL2 μ),
    Lp.coeFn_smul (average μ (hf.toLp f)) (oneL2 μ), hf.coeFn_toLp, oneL2_ae μ] with x hs hm hx h1
  rw [hs, Pi.sub_apply, hm]
  change hf.toLp f x - average μ (hf.toLp f) * oneL2 μ x = _
  rw [hx, h1, mul_one, average_toLp]

theorem norm_center_toLp_sq {f : α → ℝ} (hf : MemLp f 2 μ) :
    ‖center μ (hf.toLp f)‖ ^ 2 = ∫ x, (f x - mean μ f) ^ 2 ∂μ := by
  rw [BoundedWeight.l2_norm_sq_integral]
  apply integral_congr_ae
  filter_upwards [center_toLp_ae μ hf] with x hx
  rw [hx, Real.norm_eq_abs, sq_abs]

theorem integral_sub_const_sq {f : α → ℝ} (hf : MemLp f 2 μ) (c : ℝ) :
    (∫ x, (f x - c) ^ 2 ∂μ) =
      (∫ x, (f x) ^ 2 ∂μ) - 2 * c * (∫ x, f x ∂μ) + μ.real univ * c ^ 2 := by
  have hi : Integrable f μ := hf.integrable (by norm_num)
  have he : (fun x => (f x - c) ^ 2) = (fun x => (f x) ^ 2 - (2 * c) * f x + c ^ 2) := by
    funext x
    ring
  rw [he, integral_add (f := fun x => (f x) ^ 2 - (2 * c) * f x)
    (g := fun _ => c ^ 2) (hf.integrable_sq.sub (hi.const_mul (2 * c))) (integrable_const _),
    integral_sub (f := fun x => (f x) ^ 2) (g := fun x => (2 * c) * f x)
      hf.integrable_sq (hi.const_mul (2 * c)), integral_const_mul, integral_const]
  rfl

theorem double_integral_sq {f : α → ℝ} (hf : MemLp f 2 μ) :
    (∫ y, (∫ x, (f x - f y) ^ 2 ∂μ) ∂μ) =
      2 * μ.real univ * (∫ x, (f x) ^ 2 ∂μ) - 2 * (∫ x, f x ∂μ) ^ 2 := by
  have hi : Integrable f μ := hf.integrable (by norm_num)
  simp_rw [integral_sub_const_sq μ hf]
  rw [integral_add
    (f := fun y => (∫ x, (f x) ^ 2 ∂μ) - 2 * f y * (∫ x, f x ∂μ))
    (g := fun y => μ.real univ * (f y) ^ 2)
    ((integrable_const _).sub ((hi.const_mul 2).mul_const _)) (hf.integrable_sq.const_mul _),
    integral_sub (f := fun _ => ∫ x, (f x) ^ 2 ∂μ)
    (g := fun y => 2 * f y * (∫ x, f x ∂μ)) (integrable_const _) ((hi.const_mul 2).mul_const _),
    integral_const, integral_mul_const, integral_const_mul, integral_const_mul]
  simp only [smul_eq_mul]
  ring

theorem variance_identity {f : α → ℝ} (hf : MemLp f 2 μ) (hm : μ.real univ ≠ 0) :
    (∫ x, (f x - mean μ f) ^ 2 ∂μ) =
      (2 * μ.real univ)⁻¹ * (∫ y, (∫ x, (f x - f y) ^ 2 ∂μ) ∂μ) := by
  rw [integral_sub_const_sq μ hf, double_integral_sq μ hf, mean]
  field_simp
  ring

end HotSpots.FiniteMean
