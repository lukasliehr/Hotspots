import HotSpots.Barrel.RadialSpectrum.L2VectorMultiplier

/-! The adjoint of multiplication by a bounded vector field is its pointwise
inner product. Unit vector fields give an exact left inverse. -/

noncomputable section
set_option autoImplicit false
open MeasureTheory Set Filter

namespace HotSpots.L2InnerMultiplier

variable {α E : Type*} [MeasurableSpace α] {μ : Measure α}
  [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  (D : α → E) (hD : AEStronglyMeasurable D μ) {C : ℝ} (hC : 0 ≤ C)
  (hb : ∀ᵐ x ∂μ, ‖D x‖ ≤ C)

include hD hb in
theorem memLp {f : α → E} (hf : MemLp f 2 μ) : MemLp (fun x => inner ℝ (D x) (f x)) 2 μ := by
  apply hf.of_le_mul (c := C) (hD.inner hf.1)
  filter_upwards [hb] with x hx
  exact (norm_inner_le_norm (𝕜 := ℝ) (D x) (f x)).trans (mul_le_mul_of_nonneg_right hx (norm_nonneg _))

def value (f : Lp E 2 μ) : Lp ℝ 2 μ :=
  (memLp D hD hb (Lp.memLp f)).toLp (fun x => inner ℝ (D x) (f x))

theorem value_ae (f : Lp E 2 μ) : value D hD hb f =ᵐ[μ] (fun x => inner ℝ (D x) (f x)) :=
  (memLp D hD hb (Lp.memLp f)).coeFn_toLp

theorem value_add (f g : Lp E 2 μ) : value D hD hb (f + g) = value D hD hb f + value D hD hb g := by
  apply Lp.ext
  filter_upwards [value_ae D hD hb (f + g), value_ae D hD hb f, value_ae D hD hb g,
    Lp.coeFn_add f g, Lp.coeFn_add (value D hD hb f) (value D hD hb g)] with x hs hf hg hi ho
  rw [hs, hi, ho]
  change inner ℝ (D x) (f x + g x) = value D hD hb f x + value D hD hb g x
  rw [hf, hg, inner_add_right]

theorem value_smul (c : ℝ) (f : Lp E 2 μ) : value D hD hb (c • f) = c • value D hD hb f := by
  apply Lp.ext
  filter_upwards [value_ae D hD hb (c • f), value_ae D hD hb f,
    Lp.coeFn_smul c f, Lp.coeFn_smul c (value D hD hb f)] with x hs hf hi ho
  rw [hs, hi, ho]
  change inner ℝ (D x) (c • f x) = c * value D hD hb f x
  rw [hf, real_inner_smul_right]

include hC in
theorem value_norm_le (f : Lp E 2 μ) : ‖value D hD hb f‖ ≤ C * ‖f‖ := by
  apply (sq_le_sq₀ (norm_nonneg _) (mul_nonneg hC (norm_nonneg _))).mp
  rw [value, Sobolev.norm_toLp_sq, mul_pow, BoundedWeight.l2_norm_sq_integral, ← integral_const_mul]
  apply integral_mono_ae (memLp D hD hb (Lp.memLp f)).norm.integrable_sq
    ((Lp.memLp f).norm.integrable_sq.const_mul _)
  filter_upwards [hb] with x hx
  have h := (norm_inner_le_norm (𝕜 := ℝ) (D x) (f x)).trans (mul_le_mul_of_nonneg_right hx (norm_nonneg _))
  simpa only [mul_pow] using pow_le_pow_left₀ (norm_nonneg _) h 2

def map : Lp E 2 μ →L[ℝ] Lp ℝ 2 μ :=
  LinearMap.mkContinuous
    { toFun := value D hD hb
      map_add' := value_add D hD hb
      map_smul' := fun c f => by simpa using value_smul D hD hb c f }
    C (fun f => value_norm_le D hD hC hb f)

theorem map_ae (f : Lp E 2 μ) : map D hD hC hb f =ᵐ[μ] (fun x => inner ℝ (D x) (f x)) :=
  value_ae D hD hb f

theorem multiplication_inner (f : Lp ℝ 2 μ) (G : Lp E 2 μ) :
    inner ℝ (L2VectorMultiplier.map D hD hC hb f) G = inner ℝ f (map D hD hC hb G) := by
  rw [L2.inner_def, L2.inner_def]
  apply integral_congr_ae
  filter_upwards [L2VectorMultiplier.map_ae D hD hC hb f, map_ae D hD hC hb G] with x hf hG
  rw [hf, hG, real_inner_smul_left, RCLike.inner_apply, conj_trivial]
  ring

theorem inner_multiplication (hunit : ∀ᵐ x ∂μ, ‖D x‖ = 1) (f : Lp ℝ 2 μ) :
    map D hD hC hb (L2VectorMultiplier.map D hD hC hb f) = f := by
  apply Lp.ext
  filter_upwards [map_ae D hD hC hb (L2VectorMultiplier.map D hD hC hb f),
    L2VectorMultiplier.map_ae D hD hC hb f, hunit] with x hi hm hu
  rw [hi, hm, real_inner_smul_right, real_inner_self_eq_norm_sq, hu]
  simp

end HotSpots.L2InnerMultiplier
