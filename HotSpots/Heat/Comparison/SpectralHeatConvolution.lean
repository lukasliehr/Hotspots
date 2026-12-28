import HotSpots.Heat.Comparison.SpectralDuhamel
import HotSpots.Heat.Comparison.ScalarDuhamel

/-! Bochner heat convolution for arbitrary L1-in-time Hilbert-space forcing,
with its exact coefficients and contraction estimate. -/
noncomputable section
set_option autoImplicit false
open MeasureTheory Set Filter
open scoped Topology NNReal
namespace HotSpots.Spectral
variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]
  (b : HilbertBasis ℕ ℝ H) (lam : ℕ → ℝ) (hlam : ∀ i, 0 ≤ lam i)

theorem heat_apply_tendsto {α : Type*} {l : Filter α} {t : α → ℝ≥0} {t₀ : ℝ≥0}
    {f : α → H} {f₀ : H} (ht : Tendsto t l (𝓝 t₀)) (hf : Tendsto f l (𝓝 f₀)) :
    Tendsto (fun a => heat b lam hlam (t a) (f a)) l (𝓝 (heat b lam hlam t₀ f₀)) := by
  apply tendsto_iff_norm_sub_tendsto_zero.mpr
  have hlim : Tendsto (fun a => ‖f a - f₀‖ + ‖heat b lam hlam (t a) f₀ - heat b lam hlam t₀ f₀‖)
      l (𝓝 0) := by
    simpa only [add_zero, Function.comp_def] using (tendsto_iff_norm_sub_tendsto_zero.mp hf).add
      (tendsto_iff_norm_sub_tendsto_zero.mp ((heat_continuous b lam hlam f₀).continuousAt.tendsto.comp ht))
  apply squeeze_zero (fun _ => norm_nonneg _) _ hlim
  intro a
  calc
    _ ≤ ‖heat b lam hlam (t a) (f a) - heat b lam hlam (t a) f₀‖ +
        ‖heat b lam hlam (t a) f₀ - heat b lam hlam t₀ f₀‖ := by
      simpa only [dist_eq_norm] using dist_triangle
        (heat b lam hlam (t a) (f a)) (heat b lam hlam (t a) f₀) (heat b lam hlam t₀ f₀)
    _ ≤ _ := by
      rw [← map_sub]
      exact add_le_add (heat_norm_le b lam hlam (t a) (f a - f₀)) le_rfl

theorem heat_action_continuous : Continuous (fun p : ℝ≥0 × H => heat b lam hlam p.1 p.2) := by
  apply continuous_iff_continuousAt.mpr
  intro p
  exact heat_apply_tendsto b lam hlam continuous_fst.continuousAt.tendsto continuous_snd.continuousAt.tendsto

def heatConvolution (F : ℝ → H) (t : ℝ) : H :=
  ∫ s in (0 : ℝ)..t, heat b lam hlam (t - s).toNNReal (F s)

theorem heatConvolution_integrable {F : ℝ → H} {t : ℝ}
    (hF : IntervalIntegrable F volume 0 t) :
    IntervalIntegrable (fun s => heat b lam hlam (t - s).toNNReal (F s)) volume 0 t := by
  have hmF : AEStronglyMeasurable F (volume.restrict (uIoc 0 t)) := hF.def'.aestronglyMeasurable
  have hmT : AEStronglyMeasurable (fun s : ℝ => (t - s).toNNReal) (volume.restrict (uIoc 0 t)) :=
    (continuous_real_toNNReal.comp (continuous_const.sub continuous_id)).aestronglyMeasurable
  have hm := (heat_action_continuous b lam hlam).comp_aestronglyMeasurable (hmT.prodMk hmF)
  exact hF.mono_fun hm (Eventually.of_forall fun s => heat_norm_le b lam hlam _ _)

theorem heatConvolution_norm_le {F : ℝ → H} {t : ℝ} (ht : 0 ≤ t)
    (hF : IntervalIntegrable F volume 0 t) :
    ‖heatConvolution b lam hlam F t‖ ≤ ∫ s in (0 : ℝ)..t, ‖F s‖ := by
  apply intervalIntegral.norm_integral_le_of_norm_le ht
  · exact Eventually.of_forall fun s _ => heat_norm_le b lam hlam _ _
  · exact hF.norm

theorem heatConvolution_inner {F : ℝ → H} {t : ℝ}
    (hF : IntervalIntegrable F volume 0 t) (h : H) :
    inner ℝ (heatConvolution b lam hlam F t) h =
      ∫ s in (0 : ℝ)..t, inner ℝ (heat b lam hlam (t - s).toNNReal (F s)) h := by
  have hi := (innerSL ℝ h).intervalIntegral_comp_comm (heatConvolution_integrable b lam hlam hF)
  simpa only [innerSL_apply_apply, real_inner_comm, heatConvolution] using hi.symm

theorem heatConvolution_coefficient {F : ℝ → H} {t : ℝ} (ht : 0 ≤ t)
    (hF : IntervalIntegrable F volume 0 t) (i : ℕ) :
    inner ℝ (heatConvolution b lam hlam F t) (b i) =
      ∫ s in (0 : ℝ)..t, Real.exp (-lam i * (t - s)) * inner ℝ (F s) (b i) := by
  rw [heatConvolution_inner b lam hlam hF]
  apply intervalIntegral.integral_congr
  intro s hs
  dsimp only
  rw [heat_inner, heatFactor, Real.coe_toNNReal _ (sub_nonneg.mpr (uIcc_of_le ht ▸ hs).2)]

theorem time_dependent_duhamel {u F : ℝ → H} {t : ℝ} (ht : 0 ≤ t)
    (hF : IntervalIntegrable F volume 0 t)
    (hu : ∀ i, AbsolutelyContinuousOnInterval (fun s => inner ℝ (u s) (b i)) 0 t)
    (hODE : ∀ i, ∀ᵐ s ∂volume, s ∈ uIcc 0 t →
      HasDerivAt (fun r => inner ℝ (u r) (b i))
        (inner ℝ (F s) (b i) - lam i * inner ℝ (u s) (b i)) s) :
    u t = heat b lam hlam t.toNNReal (u 0) + heatConvolution b lam hlam F t := by
  apply basis_ext b
  intro i
  rw [inner_add_left, heat_inner, heatFactor, Real.coe_toNNReal t ht,
    heatConvolution_coefficient b lam hlam ht hF]
  exact scalar_duhamel (lam i) t (hu i) (hODE i)

end HotSpots.Spectral
