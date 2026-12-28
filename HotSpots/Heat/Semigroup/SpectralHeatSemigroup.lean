import HotSpots.Heat.Semigroup.BoundedDiagonal

/-! # The spectral heat semigroup and strong continuity -/

noncomputable section
set_option autoImplicit false

namespace HotSpots.Spectral

open Filter
open scoped Topology NNReal

def heatFactor (μ : ℝ) (t : ℝ≥0) : ℝ := Real.exp (-μ * t)

theorem heatFactor_pos (μ : ℝ) (t : ℝ≥0) : 0 < heatFactor μ t := Real.exp_pos _

theorem heatFactor_le_one {μ : ℝ} (hμ : 0 ≤ μ) (t : ℝ≥0) : heatFactor μ t ≤ 1 :=
  Real.exp_le_one_iff.mpr (mul_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr hμ) t.coe_nonneg)

theorem heatFactor_abs_le_one {μ : ℝ} (hμ : 0 ≤ μ) (t : ℝ≥0) : |heatFactor μ t| ≤ 1 := by
  rw [abs_of_pos (heatFactor_pos μ t)]
  exact heatFactor_le_one hμ t

theorem heatFactor_add (μ : ℝ) (s t : ℝ≥0) :
    heatFactor μ (s + t) = heatFactor μ s * heatFactor μ t := by
  simp only [heatFactor, NNReal.coe_add, mul_add, Real.exp_add]

theorem heatFactor_zero (μ : ℝ) : heatFactor μ 0 = 1 := by simp [heatFactor]

theorem heatFactor_continuous (μ : ℝ) : Continuous (heatFactor μ) := by
  unfold heatFactor
  fun_prop

theorem heatFactor_sub_abs_le_one {μ : ℝ} (hμ : 0 ≤ μ) (s t : ℝ≥0) :
    |heatFactor μ s - heatFactor μ t| ≤ 1 := by
  apply abs_le.mpr
  have hs := heatFactor_pos μ s
  have ht := heatFactor_pos μ t
  have hs1 := heatFactor_le_one hμ s
  have ht1 := heatFactor_le_one hμ t
  constructor <;> linarith

variable {H ι : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]

theorem basis_ext (b : HilbertBasis ι ℝ H) {f g : H}
    (h : ∀ i, inner ℝ f (b i) = inner ℝ g (b i)) : f = g := by
  apply sub_eq_zero.mp
  apply Variational.eq_zero_of_basis_inner b
  intro i
  rw [inner_sub_left, h, sub_self]

variable (b : HilbertBasis ι ℝ H) (μ : ι → ℝ) (hμ : ∀ i, 0 ≤ μ i)

def heat (t : ℝ≥0) : H →L[ℝ] H :=
  diagonal (fun i => heatFactor (μ i) t) 1 zero_le_one (fun i => heatFactor_abs_le_one (hμ i) t) b

theorem heat_inner (t : ℝ≥0) (f : H) (i : ι) :
    inner ℝ (heat b μ hμ t f) (b i) = heatFactor (μ i) t * inner ℝ f (b i) :=
  diagonal_inner _ _ _ _ b f i

theorem heat_norm_le (t : ℝ≥0) (f : H) : ‖heat b μ hμ t f‖ ≤ ‖f‖ := by
  simpa only [heat, one_mul] using diagonal_norm_le (fun i => heatFactor (μ i) t) 1
    zero_le_one (fun i => heatFactor_abs_le_one (hμ i) t) b f

theorem heat_opNorm_le_one (t : ℝ≥0) : ‖heat b μ hμ t‖ ≤ 1 :=
  diagonal_opNorm_le _ _ _ _ b

theorem heat_selfAdjoint [CompleteSpace H] (t : ℝ≥0) : IsSelfAdjoint (heat b μ hμ t) :=
  diagonal_selfAdjoint _ _ _ _ b

theorem heat_zero : heat b μ hμ 0 = ContinuousLinearMap.id ℝ H := by
  apply ContinuousLinearMap.ext
  intro f
  apply basis_ext b
  intro i
  simp only [heat_inner, heatFactor_zero, one_mul, ContinuousLinearMap.id_apply]

theorem heat_add (s t : ℝ≥0) : heat b μ hμ (s + t) = (heat b μ hμ s).comp (heat b μ hμ t) := by
  apply ContinuousLinearMap.ext
  intro f
  apply basis_ext b
  intro i
  simp only [ContinuousLinearMap.comp_apply, heat_inner, heatFactor_add, mul_assoc]

theorem heat_basis (t : ℝ≥0) (i : ι) : heat b μ hμ t (b i) = heatFactor (μ i) t • b i :=
  diagonal_basis _ _ _ _ b i

theorem heat_hasSum (t : ℝ≥0) (f : H) :
    HasSum (fun i => (heatFactor (μ i) t * inner ℝ f (b i)) • b i) (heat b μ hμ t f) :=
  diagonal_hasSum _ _ _ _ b f

theorem heat_diff_norm_sq (s t : ℝ≥0) (f : H) :
    HasSum (fun i => (heatFactor (μ i) s - heatFactor (μ i) t) ^ 2 * (inner ℝ f (b i)) ^ 2)
      (‖heat b μ hμ s f - heat b μ hμ t f‖ ^ 2) := by
  let x := heat b μ hμ s f - heat b μ hμ t f
  have hx (i : ι) : inner ℝ x (b i) =
      (heatFactor (μ i) s - heatFactor (μ i) t) * inner ℝ f (b i) := by
    change inner ℝ (heat b μ hμ s f - heat b μ hμ t f) (b i) = _
    rw [inner_sub_left, heat_inner, heat_inner, sub_mul]
  have h := b.hasSum_inner_mul_inner x x
  simpa only [real_inner_comm x (b _), ← pow_two, hx, mul_pow, real_inner_self_eq_norm_sq] using h

theorem heat_continuous (f : H) : Continuous (fun t : ℝ≥0 => heat b μ hμ t f) := by
  have hsum : Summable (fun i => (inner ℝ f (b i)) ^ 2) := by
    simpa only [real_inner_comm f (b _), ← pow_two] using b.summable_inner_mul_inner f f
  apply continuous_iff_continuousAt.mpr
  intro t₀
  have hterm (i : ι) : Tendsto
      (fun t : ℝ≥0 => (heatFactor (μ i) t - heatFactor (μ i) t₀) ^ 2 * (inner ℝ f (b i)) ^ 2)
      (𝓝 t₀) (𝓝 (0 : ℝ)) := by
    have h := ((((heatFactor_continuous (μ i)).tendsto t₀).sub_const
      (heatFactor (μ i) t₀)).pow 2).mul_const ((inner ℝ f (b i)) ^ 2)
    simpa only [sub_self, zero_pow (by decide : (2 : ℕ) ≠ 0), zero_mul] using h
  have hbound (t : ℝ≥0) (i : ι) :
      ‖(heatFactor (μ i) t - heatFactor (μ i) t₀) ^ 2 * (inner ℝ f (b i)) ^ 2‖ ≤
        (inner ℝ f (b i)) ^ 2 := by
    rw [Real.norm_of_nonneg (mul_nonneg (sq_nonneg _) (sq_nonneg _))]
    have hs : (heatFactor (μ i) t - heatFactor (μ i) t₀) ^ 2 ≤ 1 := by
      nlinarith [sq_abs (heatFactor (μ i) t - heatFactor (μ i) t₀),
        heatFactor_sub_abs_le_one (hμ i) t t₀,
        abs_nonneg (heatFactor (μ i) t - heatFactor (μ i) t₀)]
    simpa only [one_mul] using mul_le_mul_of_nonneg_right hs (sq_nonneg (inner ℝ f (b i)))
  have hlim := tendsto_tsum_of_dominated_convergence hsum hterm
    (Eventually.of_forall hbound)
  simp only [tsum_zero] at hlim
  have hnorm : Tendsto (fun t : ℝ≥0 => ‖heat b μ hμ t f - heat b μ hμ t₀ f‖ ^ 2)
      (𝓝 t₀) (𝓝 0) := by
    convert hlim using 1
    funext t
    exact (heat_diff_norm_sq b μ hμ t t₀ f).tsum_eq.symm
  apply tendsto_iff_norm_sub_tendsto_zero.mpr
  have h := Real.continuous_sqrt.continuousAt.tendsto.comp hnorm
  simpa only [Function.comp_def, Real.sqrt_sq_eq_abs, abs_norm, Real.sqrt_zero] using h

end HotSpots.Spectral
