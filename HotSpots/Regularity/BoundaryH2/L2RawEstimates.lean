import HotSpots.Sobolev.Cylinder.SobolevNormFormula

/-! Norm estimates for raw L2 representatives. Every use of the real norm
is accompanied by its actual MemLp hypothesis. -/
noncomputable section
set_option autoImplicit false
open MeasureTheory Set Filter

namespace HotSpots.L2Raw
variable {α E F : Type*} [MeasurableSpace α] {μ : Measure α}
  [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [NormedAddCommGroup F] [InnerProductSpace ℝ F]

def size (μ : Measure α) (f : α → E) : ℝ := (eLpNorm f 2 μ).toReal

theorem size_nonneg (f : α → E) : 0 ≤ size μ f := ENNReal.toReal_nonneg

theorem size_eq_norm {f : α → E} (hf : MemLp f 2 μ) : size μ f = ‖hf.toLp f‖ := by
  rw [Lp.norm_toLp]
  rfl

theorem size_congr {f g : α → E} (he : f =ᵐ[μ] g) : size μ f = size μ g := by
  unfold size
  rw [eLpNorm_congr_ae he]

theorem size_sq {f : α → E} (hf : MemLp f 2 μ) :
    size μ f ^ 2 = ∫ x, ‖f x‖ ^ 2 ∂μ := by
  rw [size_eq_norm hf, Sobolev.norm_toLp_sq]

theorem size_lp (f : Lp E 2 μ) : size μ (f : α → E) = ‖f‖ := by
  rw [size_eq_norm (Lp.memLp f)]
  congr 1
  exact Lp.ext (Lp.memLp f).coeFn_toLp

theorem size_add_le {f g : α → E} (hf : MemLp f 2 μ) (hg : MemLp g 2 μ) :
    size μ (f + g) ≤ size μ f + size μ g := by
  rw [size_eq_norm (hf.add hg), size_eq_norm hf, size_eq_norm hg]
  have he : (hf.add hg).toLp (f + g) = hf.toLp f + hg.toLp g := by
    apply Lp.ext
    filter_upwards [(hf.add hg).coeFn_toLp, Lp.coeFn_add (hf.toLp f) (hg.toLp g),
      hf.coeFn_toLp, hg.coeFn_toLp] with x h₁ h₂ h₃ h₄
    simp only [h₁, h₂, Pi.add_apply, h₃, h₄]
  rw [he]
  exact norm_add_le _ _

theorem size_le_mul {f : α → E} {g : α → F} (hf : MemLp f 2 μ) (hg : MemLp g 2 μ)
    {C : ℝ} (hC : 0 ≤ C) (hb : ∀ᵐ x ∂μ, ‖g x‖ ≤ C * ‖f x‖) :
    size μ g ≤ C * size μ f := by
  apply (sq_le_sq₀ (size_nonneg _) (mul_nonneg hC (size_nonneg _))).mp
  rw [mul_pow, size_sq hf, size_sq hg, ← integral_const_mul]
  apply integral_mono_ae hg.norm.integrable_sq (hf.norm.integrable_sq.const_mul _)
  filter_upwards [hb] with x hx
  simpa only [mul_pow] using pow_le_pow_left₀ (norm_nonneg _) hx 2

theorem integral_inner_le {f g : α → E} (hf : MemLp f 2 μ) (hg : MemLp g 2 μ) :
    |∫ x, inner ℝ (f x) (g x) ∂μ| ≤ size μ f * size μ g := by
  rw [size_eq_norm hf, size_eq_norm hg]
  convert abs_real_inner_le_norm (hf.toLp f) (hg.toLp g) using 1
  rw [L2.inner_def]
  congr 1
  apply integral_congr_ae
  filter_upwards [hf.coeFn_toLp, hg.coeFn_toLp] with x hx hy
  rw [hx, hy]

theorem integrable_inner {f g : α → E} (hf : MemLp f 2 μ) (hg : MemLp g 2 μ) :
    Integrable (fun x => inner ℝ (f x) (g x)) μ :=
  (hf.norm.integrable_mul hg.norm).mono' (hf.1.inner hg.1)
    (Eventually.of_forall fun x => norm_inner_le_norm (f x) (g x))

theorem integral_mul_le {f g : α → ℝ} (hf : MemLp f 2 μ) (hg : MemLp g 2 μ) :
    |∫ x, f x * g x ∂μ| ≤ size μ f * size μ g := by
  simpa only [RCLike.inner_apply, conj_trivial, mul_comm] using integral_inner_le hf hg

theorem operator_memLp {A : α → E →L[ℝ] F} (hA : AEStronglyMeasurable A μ)
    {f : α → E} (hf : MemLp f 2 μ) {C : ℝ} (hb : ∀ᵐ x ∂μ, ‖A x‖ ≤ C) :
    MemLp (fun x => A x (f x)) 2 μ := by
  apply hf.of_le_mul (c := C)
    ((continuous_fst.clm_apply continuous_snd).comp_aestronglyMeasurable (hA.prodMk hf.1))
  filter_upwards [hb] with x hx
  exact ((A x).le_opNorm (f x)).trans (mul_le_mul_of_nonneg_right hx (norm_nonneg _))

end HotSpots.L2Raw
