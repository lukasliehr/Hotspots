import HotSpots.Definitions

/-!
# Bounded positive changes of measure

An admissible weight records only the measurable density and its actual
positive lower and finite upper bounds. All measure and L² equivalences
are proved below. Blueprint: `lem:weak-gradient-weighted`.
-/

noncomputable section
set_option autoImplicit false
open MeasureTheory Filter Set
open scoped NNReal ENNReal

namespace HotSpots

variable {α : Type*} [MeasurableSpace α]

structure BoundedWeight (μ : Measure α) where
  density : α → ℝ≥0
  measurable : AEMeasurable density μ
  lower : ℝ≥0
  upper : ℝ≥0
  lower_pos : 0 < lower
  lower_bound : ∀ᵐ x ∂μ, lower ≤ density x
  upper_bound : ∀ᵐ x ∂μ, density x ≤ upper

namespace BoundedWeight

variable {μ : Measure α} (w : BoundedWeight μ)

def measure : Measure α := μ.withDensity (fun x => (w.density x : ℝ≥0∞))

theorem lower_smul_le : (w.lower : ℝ≥0∞) • μ ≤ w.measure := by
  rw [← withDensity_const]
  apply withDensity_mono
  filter_upwards [w.lower_bound] with x hx
  exact_mod_cast hx

theorem measure_le_upper : w.measure ≤ (w.upper : ℝ≥0∞) • μ := by
  rw [← withDensity_const]
  apply withDensity_mono
  filter_upwards [w.upper_bound] with x hx
  exact_mod_cast hx

theorem lower_ne_zero : (w.lower : ℝ≥0∞) ≠ 0 := by
  exact_mod_cast w.lower_pos.ne'

theorem base_le_inverse : μ ≤ (w.lower : ℝ≥0∞)⁻¹ • w.measure := by
  have h := smul_le_smul_left (w.lower : ℝ≥0∞)⁻¹ w.lower_smul_le
  simpa only [smul_smul, ENNReal.inv_mul_cancel w.lower_ne_zero ENNReal.coe_ne_top,
    one_smul] using h

theorem absolutelyContinuous : w.measure ≪ μ :=
  Measure.absolutelyContinuous_of_le_smul w.measure_le_upper

theorem base_absolutelyContinuous : μ ≪ w.measure :=
  Measure.absolutelyContinuous_of_le_smul w.base_le_inverse

theorem ae_iff {P : α → Prop} : (∀ᵐ x ∂w.measure, P x) ↔ ∀ᵐ x ∂μ, P x :=
  ⟨fun h => w.base_absolutelyContinuous.ae_le h, fun h => w.absolutelyContinuous.ae_le h⟩

theorem memLp_iff {E : Type*} [NormedAddCommGroup E] {p : ℝ≥0∞} {f : α → E} :
    MemLp f p w.measure ↔ MemLp f p μ :=
  ⟨fun h => h.of_measure_le_smul (by simpa using w.lower_ne_zero) w.base_le_inverse,
    fun h => h.of_measure_le_smul ENNReal.coe_ne_top w.measure_le_upper⟩

variable (E : Type*) [NormedAddCommGroup E] [NormedSpace ℝ E]

def toBase : Lp E 2 w.measure →L[ℝ] Lp E 2 μ :=
  Lp.LpToLpOfMeasureLeSMul (by simpa using w.lower_ne_zero) w.base_le_inverse

def fromBase : Lp E 2 μ →L[ℝ] Lp E 2 w.measure :=
  Lp.LpToLpOfMeasureLeSMul ENNReal.coe_ne_top w.measure_le_upper

theorem toBase_ae (f : Lp E 2 w.measure) : w.toBase E f =ᵐ[μ] f :=
  Lp.coeFn_LpToLpOfMeasureLeSMul _ _ _

theorem fromBase_ae (f : Lp E 2 μ) : w.fromBase E f =ᵐ[w.measure] f :=
  Lp.coeFn_LpToLpOfMeasureLeSMul _ _ _

theorem toBase_fromBase (f : Lp E 2 μ) : w.toBase E (w.fromBase E f) = f := by
  apply Lp.ext
  exact (w.toBase_ae E _).trans (w.base_absolutelyContinuous.ae_eq (w.fromBase_ae E f))

theorem fromBase_toBase (f : Lp E 2 w.measure) : w.fromBase E (w.toBase E f) = f := by
  apply Lp.ext
  exact (w.fromBase_ae E _).trans (w.absolutelyContinuous.ae_eq (w.toBase_ae E f))

/-- The canonical equivalence preserves representatives, but changes the L² norm. -/
def lpEquiv : Lp E 2 μ ≃L[ℝ] Lp E 2 w.measure where
  toFun := w.fromBase E
  invFun := w.toBase E
  map_add' := map_add (w.fromBase E)
  map_smul' := map_smul (w.fromBase E)
  left_inv := w.toBase_fromBase E
  right_inv := w.fromBase_toBase E
  continuous_toFun := (w.fromBase E).continuous
  continuous_invFun := (w.toBase E).continuous

theorem integral_density {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    (f : α → F) : (∫ x, f x ∂w.measure) = ∫ x, (w.density x : ℝ) • f x ∂μ :=
  integral_withDensity_eq_integral_smul₀ w.measurable f

section NormComparison

variable {F : Type*} [NormedAddCommGroup F] [InnerProductSpace ℝ F]

theorem l2_norm_sq_integral {ν : Measure α} (f : Lp F 2 ν) :
    ‖f‖ ^ 2 = ∫ x, ‖f x‖ ^ 2 ∂ν := by
  rw [pow_two, ← real_inner_self_eq_norm_mul_norm, L2.inner_def]
  simp only [real_inner_self_eq_norm_mul_norm, pow_two]

theorem norm_fromBase_sq (f : Lp F 2 μ) :
    ‖w.fromBase F f‖ ^ 2 = ∫ x, (w.density x : ℝ) * ‖f x‖ ^ 2 ∂μ := by
  rw [l2_norm_sq_integral]
  have h : (∫ x, ‖w.fromBase F f x‖ ^ 2 ∂w.measure) =
      ∫ x, ‖f x‖ ^ 2 ∂w.measure := by
    apply integral_congr_ae
    filter_upwards [w.fromBase_ae F f] with x hx
    rw [hx]
  rw [h, w.integral_density]
  rfl

omit [InnerProductSpace ℝ F] in
theorem density_norm_sq_integrable (f : Lp F 2 μ) :
    Integrable (fun x => (w.density x : ℝ) * ‖f x‖ ^ 2) μ := by
  have hf : MemLp (fun x => f x) 2 w.measure := w.memLp_iff.mpr (Lp.memLp f)
  exact (integrable_withDensity_iff_integrable_coe_smul₀ w.measurable).mp
    hf.norm.integrable_sq

theorem norm_fromBase_sq_le (f : Lp F 2 μ) :
    ‖w.fromBase F f‖ ^ 2 ≤ (w.upper : ℝ) * ‖f‖ ^ 2 := by
  rw [w.norm_fromBase_sq, l2_norm_sq_integral, ← integral_const_mul]
  apply integral_mono_ae (w.density_norm_sq_integrable f)
    ((Lp.memLp f).norm.integrable_sq.const_mul _)
  filter_upwards [w.upper_bound] with x hx
  exact mul_le_mul_of_nonneg_right (by exact_mod_cast hx) (sq_nonneg _)

theorem lower_mul_norm_sq_le (f : Lp F 2 μ) :
    (w.lower : ℝ) * ‖f‖ ^ 2 ≤ ‖w.fromBase F f‖ ^ 2 := by
  rw [w.norm_fromBase_sq, l2_norm_sq_integral, ← integral_const_mul]
  apply integral_mono_ae ((Lp.memLp f).norm.integrable_sq.const_mul _)
    (w.density_norm_sq_integrable f)
  filter_upwards [w.lower_bound] with x hx
  exact mul_le_mul_of_nonneg_right (by exact_mod_cast hx) (sq_nonneg _)

end NormComparison

end BoundedWeight
end HotSpots
