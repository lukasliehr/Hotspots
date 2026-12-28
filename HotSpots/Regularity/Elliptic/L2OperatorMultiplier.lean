import HotSpots.Regularity.BoundaryH2.L2RawEstimates

/-! A measurable uniformly bounded field of operators acts continuously on
L2; all identities are proved for the actual almost-everywhere classes. -/
noncomputable section
set_option autoImplicit false
open MeasureTheory Set Filter

namespace HotSpots.L2Operator
variable {α E F : Type*} [MeasurableSpace α] {μ : Measure α}
  [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [NormedAddCommGroup F] [InnerProductSpace ℝ F]
  (A : α → E →L[ℝ] F) (hA : AEStronglyMeasurable A μ)
  {C : ℝ} (hC : 0 ≤ C) (hb : ∀ᵐ x ∂μ, ‖A x‖ ≤ C)

def apply (f : Lp E 2 μ) : Lp F 2 μ :=
  (L2Raw.operator_memLp hA (Lp.memLp f) hb).toLp (fun x => A x (f x))

theorem apply_ae (f : Lp E 2 μ) : apply A hA hb f =ᵐ[μ] (fun x => A x (f x)) :=
  (L2Raw.operator_memLp hA (Lp.memLp f) hb).coeFn_toLp

def linear : Lp E 2 μ →ₗ[ℝ] Lp F 2 μ where
  toFun := apply A hA hb
  map_add' f g := by
    apply Lp.ext
    filter_upwards [apply_ae A hA hb (f + g), apply_ae A hA hb f, apply_ae A hA hb g,
      Lp.coeFn_add f g, Lp.coeFn_add (apply A hA hb f) (apply A hA hb g)] with x ha hf hg hfg hout
    simp only [ha, hfg, hout, Pi.add_apply, hf, hg, map_add]
  map_smul' c f := by
    apply Lp.ext
    filter_upwards [apply_ae A hA hb (c • f), apply_ae A hA hb f,
      Lp.coeFn_smul c f, Lp.coeFn_smul c (apply A hA hb f)] with x ha hf hcf hout
    simp only [ha, hcf, hout, Pi.smul_apply, hf, map_smul, RingHom.id_apply]

include hC in
theorem apply_norm_le (f : Lp E 2 μ) : ‖apply A hA hb f‖ ≤ C * ‖f‖ := by
  rw [← L2Raw.size_lp, L2Raw.size_congr (apply_ae A hA hb f), ← L2Raw.size_lp f]
  apply L2Raw.size_le_mul (Lp.memLp f) (L2Raw.operator_memLp hA (Lp.memLp f) hb) hC
  filter_upwards [hb] with x hx
  exact ((A x).le_opNorm (f x)).trans (mul_le_mul_of_nonneg_right hx (norm_nonneg _))

def map : Lp E 2 μ →L[ℝ] Lp F 2 μ :=
  (linear A hA hb).mkContinuous C (apply_norm_le A hA hC hb)

theorem map_ae (f : Lp E 2 μ) : map A hA hC hb f =ᵐ[μ] (fun x => A x (f x)) :=
  apply_ae A hA hb f

end HotSpots.L2Operator
