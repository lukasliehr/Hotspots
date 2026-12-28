import HotSpots.Sobolev.WeakGradient.WeightedMeasure

/-! Dividing an unweighted L2 test by the positive bounded density gives
the exact test for weighted weak pairings. -/

noncomputable section
set_option autoImplicit false
open MeasureTheory Set Filter

namespace HotSpots.BoundedWeight

variable {α E : Type*} [MeasurableSpace α] {μ : Measure α}
  [NormedAddCommGroup E] [InnerProductSpace ℝ E] (W : BoundedWeight μ)

theorem inverseTest_memLp (f : Lp E 2 μ) :
    MemLp (fun x => (W.density x : ℝ)⁻¹ • f x) 2 W.measure := by
  have hl : 0 < (W.lower : ℝ) := by exact_mod_cast W.lower_pos
  have hm : AEStronglyMeasurable (fun x => (W.density x : ℝ)⁻¹) μ :=
    W.measurable.coe_nnreal_real.inv.aestronglyMeasurable
  apply W.memLp_iff.mpr
  apply (Lp.memLp f).of_le_mul (c := (W.lower : ℝ)⁻¹) (hm.smul (Lp.memLp f).1)
  filter_upwards [W.lower_bound] with x hx
  have hx' : (W.lower : ℝ) ≤ (W.density x : ℝ) := by exact_mod_cast hx
  change ‖(W.density x : ℝ)⁻¹ • f x‖ ≤ (W.lower : ℝ)⁻¹ * ‖f x‖
  rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg (inv_nonneg.mpr (NNReal.coe_nonneg _))]
  exact mul_le_mul_of_nonneg_right ((inv_le_inv₀ (hl.trans_le hx') hl).mpr hx') (norm_nonneg _)

def inverseTest (f : Lp E 2 μ) : Lp E 2 W.measure :=
  (inverseTest_memLp W f).toLp (fun x => (W.density x : ℝ)⁻¹ • f x)

theorem inverseTest_ae (f : Lp E 2 μ) :
    inverseTest W f =ᵐ[W.measure] (fun x => (W.density x : ℝ)⁻¹ • f x) :=
  (inverseTest_memLp W f).coeFn_toLp

theorem inner_inverseTest (f : Lp E 2 W.measure) (g : Lp E 2 μ) :
    inner ℝ f (inverseTest W g) = inner ℝ (W.toBase E f) g := by
  rw [L2.inner_def, W.integral_density, L2.inner_def]
  apply integral_congr_ae
  filter_upwards [W.base_absolutelyContinuous.ae_eq (inverseTest_ae W g),
    W.toBase_ae E f, W.lower_bound] with x hg hf hx
  have hd : (W.density x : ℝ) ≠ 0 := by
    have hl : 0 < (W.lower : ℝ) := by exact_mod_cast W.lower_pos
    exact (hl.trans_le (by exact_mod_cast hx)).ne'
  rw [hg, hf, real_inner_smul_right]
  change (W.density x : ℝ) * ((W.density x : ℝ)⁻¹ * inner ℝ (f x) (g x)) = _
  rw [← mul_assoc, mul_inv_cancel₀ hd, one_mul]

end HotSpots.BoundedWeight
