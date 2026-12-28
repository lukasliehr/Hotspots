import HotSpots.Heat.Semigroup.NeumannHeatMass

/-! A positive symmetric L2 operator sending one below one contracts the
integral of the absolute value on a finite measure space. -/

noncomputable section
set_option autoImplicit false
open MeasureTheory Set Filter

namespace HotSpots.OrderL2

variable {α : Type*} [MeasurableSpace α] {μ : Measure α}

def absoluteL2 (f : Lp ℝ 2 μ) : Lp ℝ 2 μ := (Lp.memLp f).norm.toLp (fun x => ‖f x‖)

theorem absoluteL2_ae (f : Lp ℝ 2 μ) : absoluteL2 f =ᵐ[μ] (fun x => ‖f x‖) :=
  (Lp.memLp f).norm.coeFn_toLp

theorem order_of_nonnegative (T : Lp ℝ 2 μ →L[ℝ] Lp ℝ 2 μ)
    (hT : ∀ f, (∀ᵐ x ∂μ, 0 ≤ f x) → ∀ᵐ x ∂μ, 0 ≤ T f x)
    (f g : Lp ℝ 2 μ) (hfg : ∀ᵐ x ∂μ, f x ≤ g x) : ∀ᵐ x ∂μ, T f x ≤ T g x := by
  have hdiff : ∀ᵐ x ∂μ, 0 ≤ (g - f) x := by
    filter_upwards [hfg, Lp.coeFn_sub g f] with x hx hs
    rw [hs, Pi.sub_apply]
    exact sub_nonneg.mpr hx
  have h := hT (g - f) hdiff
  rw [map_sub] at h
  filter_upwards [h, Lp.coeFn_sub (T g) (T f)] with x hx hs
  rw [hs, Pi.sub_apply] at hx
  exact sub_nonneg.mp hx

theorem norm_le_image_absolute (T : Lp ℝ 2 μ →L[ℝ] Lp ℝ 2 μ)
    (hT : ∀ f, (∀ᵐ x ∂μ, 0 ≤ f x) → ∀ᵐ x ∂μ, 0 ≤ T f x) (f : Lp ℝ 2 μ) :
    ∀ᵐ x ∂μ, ‖T f x‖ ≤ T (absoluteL2 f) x := by
  have hlo : ∀ᵐ x ∂μ, (-absoluteL2 f) x ≤ f x := by
    filter_upwards [absoluteL2_ae f, Lp.coeFn_neg (absoluteL2 f)] with x hx hn
    rw [hn, Pi.neg_apply, hx, Real.norm_eq_abs]
    exact neg_abs_le _
  have hhi : ∀ᵐ x ∂μ, f x ≤ absoluteL2 f x := by
    filter_upwards [absoluteL2_ae f] with x hx
    rw [hx, Real.norm_eq_abs]
    exact le_abs_self _
  have hl := order_of_nonnegative T hT (-absoluteL2 f) f hlo
  rw [map_neg] at hl
  filter_upwards [hl, order_of_nonnegative T hT f (absoluteL2 f) hhi,
    Lp.coeFn_neg (T (absoluteL2 f))] with x hx hy hn
  rw [hn, Pi.neg_apply] at hx
  rw [Real.norm_eq_abs]
  exact abs_le.mpr ⟨hx, hy⟩

theorem integral_norm_le [IsFiniteMeasure μ] (T : Lp ℝ 2 μ →L[ℝ] Lp ℝ 2 μ)
    (hT : ∀ f, (∀ᵐ x ∂μ, 0 ≤ f x) → ∀ᵐ x ∂μ, 0 ≤ T f x) (hs : T.IsSymmetric)
    (h1 : ∀ᵐ x ∂μ, T (FiniteMean.oneL2 μ) x ≤ 1) (f : Lp ℝ 2 μ) :
    (∫ x, ‖T f x‖ ∂μ) ≤ ∫ x, ‖f x‖ ∂μ := by
  have hf : Integrable (fun x => ‖f x‖) μ := ((Lp.memLp f).integrable (by norm_num)).norm
  calc
    _ ≤ ∫ x, T (absoluteL2 f) x ∂μ := integral_mono_ae
      ((Lp.memLp (T f)).integrable (by norm_num)).norm
      ((Lp.memLp (T (absoluteL2 f))).integrable (by norm_num)) (norm_le_image_absolute T hT f)
    _ = inner ℝ (T (absoluteL2 f)) (FiniteMean.oneL2 μ) := (FiniteMean.inner_one_eq_integral _ _).symm
    _ = inner ℝ (absoluteL2 f) (T (FiniteMean.oneL2 μ)) := hs _ _
    _ ≤ ∫ x, ‖f x‖ ∂μ := by
      rw [L2.inner_def]
      apply integral_mono_ae (L2.integrable_inner _ _) hf
      filter_upwards [absoluteL2_ae f, h1] with x hx h1x
      change inner ℝ (absoluteL2 f x) (T (FiniteMean.oneL2 μ) x) ≤ ‖f x‖
      rw [hx, RCLike.inner_apply, conj_trivial]
      simpa only [one_mul] using mul_le_mul_of_nonneg_right h1x (norm_nonneg (f x))

end HotSpots.OrderL2
