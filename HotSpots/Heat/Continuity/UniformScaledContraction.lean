import Mathlib

/-! Uniform convergence after applying a time-dependent contraction and a
uniformly convergent scalar prefactor. -/

noncomputable section
set_option autoImplicit false
open Filter Set Metric
open scoped Topology

namespace HotSpots

/-- A uniformly convergent scalar factor and a convergent input may be passed
through any family of linear contractions, uniformly in the family
parameter.  This is the fixed-domain heat-transfer estimate. -/
theorem tendstoUniformlyOn_smul_contraction
    {I Q X : Type*} [PseudoMetricSpace Q]
    [NormedAddCommGroup X] [NormedSpace ℝ X]
    {l : Filter I} {S : Set Q} {a : I → Q → ℝ} {a0 : Q → ℝ}
    {f : I → X} {g : X} (T : Q → X →L[ℝ] X)
    (hT : ∀ q x, ‖T q x‖ ≤ ‖x‖)
    (ha : TendstoUniformlyOn a a0 l S) (hf : Tendsto f l (𝓝 g))
    (hbound : ∃ A : ℝ, 0 ≤ A ∧ ∀ᶠ i in l, ∀ q ∈ S, |a i q| ≤ A) :
    TendstoUniformlyOn (fun i q => a i q • T q (f i))
      (fun q => a0 q • T q g) l S := by
  obtain ⟨A, hA, hAbound⟩ := hbound
  apply Metric.tendstoUniformlyOn_iff.mpr
  intro ε hε
  let B : ℝ := A + ‖g‖ + 1
  have hB : 0 < B := by dsimp only [B]; positivity
  let δ : ℝ := ε / (2 * B)
  have hδ : 0 < δ := div_pos hε (mul_pos (by norm_num) hB)
  filter_upwards [hAbound, Metric.tendstoUniformlyOn_iff.mp ha δ hδ,
    Metric.tendsto_nhds.mp hf δ hδ] with i hai hscale hfi
  intro q hq
  have hscale' : |a i q - a0 q| < δ := by
    simpa only [Real.dist_eq, abs_sub_comm] using hscale q hq
  have hinput : ‖f i - g‖ < δ := by
    simpa only [dist_eq_norm] using hfi
  rw [dist_eq_norm]
  have halg : a0 q • T q g - a i q • T q (f i) =
      -(a i q • T q (f i - g) + (a i q - a0 q) • T q g) := by
    rw [map_sub]
    module
  rw [halg, norm_neg]
  calc
    ‖a i q • T q (f i - g) + (a i q - a0 q) • T q g‖
        ≤ ‖a i q • T q (f i - g)‖ + ‖(a i q - a0 q) • T q g‖ :=
          norm_add_le _ _
    _ = |a i q| * ‖T q (f i - g)‖ + |a i q - a0 q| * ‖T q g‖ := by
      rw [norm_smul, norm_smul, Real.norm_eq_abs, Real.norm_eq_abs]
    _ ≤ A * ‖f i - g‖ + |a i q - a0 q| * ‖g‖ := by
      gcongr
      · exact hai q hq
      · exact hT q (f i - g)
      · exact hT q g
    _ ≤ A * δ + δ * ‖g‖ := by
      exact add_le_add
        (mul_le_mul_of_nonneg_left hinput.le hA)
        (mul_le_mul_of_nonneg_right hscale'.le (norm_nonneg g))
    _ = δ * (A + ‖g‖) := by ring
    _ < δ * (2 * B) := by
      apply mul_lt_mul_of_pos_left _ hδ
      dsimp only [B]
      nlinarith [hA, norm_nonneg g]
    _ = ε := by
      dsimp only [δ]
      field_simp

end HotSpots
