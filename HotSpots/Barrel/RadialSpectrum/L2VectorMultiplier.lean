import HotSpots.Sobolev.Cylinder.SobolevNormFormula

/-! Multiplication of scalar L2 classes by an actual bounded measurable
vector field, as a continuous linear map with its exact representative. -/

noncomputable section
set_option autoImplicit false
open MeasureTheory Set Filter

namespace HotSpots.L2VectorMultiplier

variable {α E : Type*} [MeasurableSpace α] {μ : Measure α}
  [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  (D : α → E) (hD : AEStronglyMeasurable D μ) {C : ℝ} (hC : 0 ≤ C)
  (hb : ∀ᵐ x ∂μ, ‖D x‖ ≤ C)

include hD hb in
theorem memLp {f : α → ℝ} (hf : MemLp f 2 μ) : MemLp (fun x => f x • D x) 2 μ := by
  apply hf.of_le_mul (c := C) (hf.1.smul hD)
  filter_upwards [hb] with x hx
  change ‖f x • D x‖ ≤ C * ‖f x‖
  rw [norm_smul, mul_comm C]
  exact mul_le_mul_of_nonneg_left hx (norm_nonneg _)

def value (f : Lp ℝ 2 μ) : Lp E 2 μ := (memLp D hD hb (Lp.memLp f)).toLp (fun x => f x • D x)

theorem value_ae (f : Lp ℝ 2 μ) : value D hD hb f =ᵐ[μ] (fun x => f x • D x) :=
  (memLp D hD hb (Lp.memLp f)).coeFn_toLp

theorem value_add (f g : Lp ℝ 2 μ) : value D hD hb (f + g) = value D hD hb f + value D hD hb g := by
  apply Lp.ext
  filter_upwards [value_ae D hD hb (f + g), value_ae D hD hb f, value_ae D hD hb g,
    Lp.coeFn_add f g, Lp.coeFn_add (value D hD hb f) (value D hD hb g)] with x hs hf hg hi ho
  rw [hs, hi, ho]
  change (f x + g x) • D x = value D hD hb f x + value D hD hb g x
  rw [hf, hg, add_smul]

theorem value_smul (c : ℝ) (f : Lp ℝ 2 μ) : value D hD hb (c • f) = c • value D hD hb f := by
  apply Lp.ext
  filter_upwards [value_ae D hD hb (c • f), value_ae D hD hb f,
    Lp.coeFn_smul c f, Lp.coeFn_smul c (value D hD hb f)] with x hs hf hi ho
  rw [hs, hi, ho]
  change (c * f x) • D x = c • value D hD hb f x
  rw [hf, mul_smul]

include hC in
theorem value_norm_le (f : Lp ℝ 2 μ) : ‖value D hD hb f‖ ≤ C * ‖f‖ := by
  apply (sq_le_sq₀ (norm_nonneg _) (mul_nonneg hC (norm_nonneg _))).mp
  rw [value, Sobolev.norm_toLp_sq, mul_pow, BoundedWeight.l2_norm_sq_integral, ← integral_const_mul]
  apply integral_mono_ae (memLp D hD hb (Lp.memLp f)).norm.integrable_sq
    ((Lp.memLp f).norm.integrable_sq.const_mul _)
  filter_upwards [hb] with x hx
  rw [norm_smul, mul_pow, mul_comm (‖f x‖ ^ 2)]
  exact mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (norm_nonneg _) hx 2) (sq_nonneg _)

def map : Lp ℝ 2 μ →L[ℝ] Lp E 2 μ :=
  LinearMap.mkContinuous
    { toFun := value D hD hb
      map_add' := value_add D hD hb
      map_smul' := fun c f => by simpa using value_smul D hD hb c f }
    C (fun f => by
      change ‖value D hD hb f‖ ≤ C * ‖f‖
      exact value_norm_le D hD hC hb f)

theorem map_ae (f : Lp ℝ 2 μ) : map D hD hC hb f =ᵐ[μ] (fun x => f x • D x) := value_ae D hD hb f

theorem map_norm_le (f : Lp ℝ 2 μ) : ‖map D hD hC hb f‖ ≤ C * ‖f‖ :=
  value_norm_le D hD hC hb f

end HotSpots.L2VectorMultiplier
