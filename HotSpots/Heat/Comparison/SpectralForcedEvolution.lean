import HotSpots.Heat.Comparison.SpectralHeatConvolution
import HotSpots.Heat.Comparison.ScalarForcedEvolution

/-! The actual spectral convolution constructs the unique weak solution with
absolutely continuous coefficients, for every Bochner-integrable source. -/
noncomputable section
set_option autoImplicit false
open MeasureTheory Set Filter
open scoped Topology NNReal
namespace HotSpots.Spectral
variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]
  (b : HilbertBasis ℕ ℝ H) (lam : ℕ → ℝ) (hlam : ∀ i, 0 ≤ lam i)

def forcedEvolution (u₀ : H) (F : ℝ → H) (t : ℝ) : H :=
  heat b lam hlam t.toNNReal u₀ + heatConvolution b lam hlam F t

theorem forcedEvolution_initial (u₀ : H) (F : ℝ → H) :
    forcedEvolution b lam hlam u₀ F 0 = u₀ := by
  simp [forcedEvolution, heatConvolution, heat_zero]

theorem forcing_coefficient_integrable {F : ℝ → H} {T : ℝ}
    (hF : IntervalIntegrable F volume 0 T) (i : ℕ) :
    IntervalIntegrable (fun s => inner ℝ (F s) (b i)) volume 0 T :=
  ⟨hF.1.inner_const (b i), hF.2.inner_const (b i)⟩

theorem forcedEvolution_coefficient (u₀ : H) {F : ℝ → H} {t : ℝ}
    (ht : 0 ≤ t) (hF : IntervalIntegrable F volume 0 t) (i : ℕ) :
    inner ℝ (forcedEvolution b lam hlam u₀ F t) (b i) =
      scalarForcedEvolution (lam i) (inner ℝ u₀ (b i)) (fun s => inner ℝ (F s) (b i)) t := by
  rw [forcedEvolution, inner_add_left, heat_inner, heatFactor, Real.coe_toNNReal t ht,
    heatConvolution_coefficient b lam hlam ht hF]
  have he (s : ℝ) : Real.exp (-lam i * (t - s)) * inner ℝ (F s) (b i) =
      Real.exp (-lam i * t) * (Real.exp (lam i * s) * inner ℝ (F s) (b i)) := by
    rw [← mul_assoc, ← Real.exp_add]
    congr 2
    ring
  simp_rw [he]
  rw [intervalIntegral.integral_const_mul]
  unfold scalarForcedEvolution
  ring

theorem forcedEvolution_coefficient_eqOn (u₀ : H) {F : ℝ → H} {T : ℝ} (hT : 0 ≤ T)
    (hF : IntervalIntegrable F volume 0 T) (i : ℕ) :
    EqOn (fun s => inner ℝ (forcedEvolution b lam hlam u₀ F s) (b i))
      (scalarForcedEvolution (lam i) (inner ℝ u₀ (b i)) (fun s => inner ℝ (F s) (b i))) (uIcc 0 T) := by
  intro t ht
  have ht' : t ∈ Icc 0 T := uIcc_of_le hT ▸ ht
  apply forcedEvolution_coefficient b lam hlam u₀ ht'.1
  apply hF.mono_set
  rw [uIcc_of_le hT, uIcc_of_le ht'.1]
  exact Icc_subset_Icc le_rfl ht'.2

theorem forcedEvolution_coefficient_ac (u₀ : H) {F : ℝ → H} {T : ℝ} (hT : 0 ≤ T)
    (hF : IntervalIntegrable F volume 0 T) (i : ℕ) :
    AbsolutelyContinuousOnInterval (fun s => inner ℝ (forcedEvolution b lam hlam u₀ F s) (b i)) 0 T :=
  absolutelyContinuousOnInterval_congr
    (scalarForcedEvolution_ac (lam i) (inner ℝ u₀ (b i)) (forcing_coefficient_integrable b hF i))
    (forcedEvolution_coefficient_eqOn b lam hlam u₀ hT hF i)

theorem forcedEvolution_coefficient_ode (u₀ : H) {F : ℝ → H} {T : ℝ} (hT : 0 ≤ T)
    (hF : IntervalIntegrable F volume 0 T) (i : ℕ) :
    ∀ᵐ s ∂volume, s ∈ uIcc 0 T → HasDerivAt
      (fun r => inner ℝ (forcedEvolution b lam hlam u₀ F r) (b i))
      (inner ℝ (F s) (b i) - lam i * inner ℝ (forcedEvolution b lam hlam u₀ F s) (b i)) s := by
  have hode := scalarForcedEvolution_ae_derivative (lam i) (inner ℝ u₀ (b i))
    (forcing_coefficient_integrable b hF i)
  have h0 : ∀ᵐ s : ℝ ∂volume, s ≠ 0 := by simp [ae_iff]
  have hne : ∀ᵐ s : ℝ ∂volume, s ≠ T := by simp [ae_iff]
  filter_upwards [hode, h0, hne] with s hs hs0 hsT hmem
  have hmem' : s ∈ Icc 0 T := uIcc_of_le hT ▸ hmem
  have hint : s ∈ Ioo 0 T := ⟨lt_of_le_of_ne hmem'.1 hs0.symm, lt_of_le_of_ne hmem'.2 hsT⟩
  have he := forcedEvolution_coefficient_eqOn b lam hlam u₀ hT hF i
  have hlocal : (fun r => inner ℝ (forcedEvolution b lam hlam u₀ F r) (b i)) =ᶠ[𝓝 s]
      scalarForcedEvolution (lam i) (inner ℝ u₀ (b i)) (fun r => inner ℝ (F r) (b i)) := by
    filter_upwards [Icc_mem_nhds hint.1 hint.2] with r hr
    exact he (uIcc_of_le hT ▸ hr)
  have hval := he hmem
  dsimp only at hval
  rw [hval]
  exact (hs hmem).congr_of_eventuallyEq hlocal

theorem forcedEvolution_unique {u F : ℝ → H} {u₀ : H} {T : ℝ} (hT : 0 ≤ T)
    (hF : IntervalIntegrable F volume 0 T) (h₀ : u 0 = u₀)
    (hu : ∀ i, AbsolutelyContinuousOnInterval (fun s => inner ℝ (u s) (b i)) 0 T)
    (hODE : ∀ i, ∀ᵐ s ∂volume, s ∈ uIcc 0 T → HasDerivAt (fun r => inner ℝ (u r) (b i))
      (inner ℝ (F s) (b i) - lam i * inner ℝ (u s) (b i)) s) :
    EqOn u (forcedEvolution b lam hlam u₀ F) (Icc 0 T) := by
  intro t ht
  have hsub : uIcc 0 t ⊆ uIcc 0 T := by
    rw [uIcc_of_le ht.1, uIcc_of_le hT]
    exact Icc_subset_Icc le_rfl ht.2
  have h := time_dependent_duhamel b lam hlam ht.1 (hF.mono_set hsub)
    (fun i => (hu i).mono hsub) (fun i => (hODE i).mono fun s hs hst => hs (hsub hst))
  simpa only [h₀, forcedEvolution] using h

theorem heatConvolution_sub {F G : ℝ → H} {t : ℝ}
    (hF : IntervalIntegrable F volume 0 t) (hG : IntervalIntegrable G volume 0 t) :
    heatConvolution b lam hlam (fun s => F s - G s) t =
      heatConvolution b lam hlam F t - heatConvolution b lam hlam G t := by
  unfold heatConvolution
  simp_rw [map_sub]
  exact intervalIntegral.integral_sub (heatConvolution_integrable b lam hlam hF)
    (heatConvolution_integrable b lam hlam hG)

theorem forcedEvolution_stability (u₀ v₀ : H) {F G : ℝ → H} {t : ℝ} (ht : 0 ≤ t)
    (hF : IntervalIntegrable F volume 0 t) (hG : IntervalIntegrable G volume 0 t) :
    ‖forcedEvolution b lam hlam u₀ F t - forcedEvolution b lam hlam v₀ G t‖ ≤
      ‖u₀ - v₀‖ + ∫ s in (0 : ℝ)..t, ‖F s - G s‖ := by
  have he : forcedEvolution b lam hlam u₀ F t - forcedEvolution b lam hlam v₀ G t =
      heat b lam hlam t.toNNReal (u₀ - v₀) + heatConvolution b lam hlam (fun s => F s - G s) t := by
    rw [map_sub, heatConvolution_sub b lam hlam hF hG]
    unfold forcedEvolution
    abel
  rw [he]
  exact (norm_add_le _ _).trans (add_le_add (heat_norm_le b lam hlam _ _)
    (heatConvolution_norm_le b lam hlam ht (hF.sub hG)))

end HotSpots.Spectral
