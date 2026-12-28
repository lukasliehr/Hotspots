import HotSpots.Wings.SpectralLimit.WingCoreCompactnessBasic
import HotSpots.Wings.SpectralLimit.WingCorePairingLimits

/-! Core compactness with probability normalization, zero mean, and common-subsequence orthogonality. -/

noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 800000
open MeasureTheory Set Filter
open scoped NNReal Topology

namespace HotSpots.Wing
open WeightedSobolev

variable {n : ℕ} {c m : ℝ} (hc : 0 ≤ c) (hm : 0 < m)
  (hM : ∀ y : Space n, ‖y‖ ≤ 3 * Real.sqrt n → 4 * excessSum c y ≤ m ^ 2)
  (hn : 0 < n) {E : Space (n + 1) → ℝ} {K : ℝ≥0} (hE : LipschitzWith K E)
  (V : Weight (CorePotential.core n)) [IsProbabilityMeasure V.measure]
  {a : ℝ} (ha : 0 < a)
  (hscale : coreDensity E =ᵐ[volume.restrict (CorePotential.core n)] (fun z => a * (V.density z : ℝ)))
  (hEV : ConvexOn ℝ univ E) (he : ∀ z, E (Cylinder.reflection n z) = E z)
  (hP : ∀ z ∈ closure (CorePotential.core n), 0 ≤ E z)
  (e : ℕ → ℝ) (heℓ : Tendsto e atTop atTop)

include ha hscale hEV he hP heℓ

theorem core_compactness_unit (F : ∀ j, graph (weight hc hm hM hn hE (e j)))
    (hbound : ∃ B : ℝ, 0 ≤ B ∧ ∀ j,
      (∫ z, scalarMap (weight hc hm hM hn hE (e j)) (F j) z ^ 2 ∂probability hc hm hM hn hE (e j)) ≤ B ∧
      (∫ z, ‖gradientMap (weight hc hm hM hn hE (e j)) (F j) z‖ ^ 2 ∂probability hc hm hM hn hE (e j)) ≤ B)
    (hunit : ∀ j, (∫ z, scalarMap (weight hc hm hM hn hE (e j)) (F j) z ^ 2 ∂probability hc hm hM hn hE (e j)) = 1)
    (hmean : ∀ j, (∫ z, scalarMap (weight hc hm hM hn hE (e j)) (F j) z ∂probability hc hm hM hn hE (e j)) = 0) :
    ∃ f : graph V, ∃ φ : ℕ → ℕ, StrictMono φ ∧
      Tendsto (fun j => scalarMap V (coreRestriction hc hm hM hn hE V (e (φ j)) (F (φ j)))) atTop (𝓝 (scalarMap V f)) ∧
      Tendsto (fun j => energy V (coreRestriction hc hm hM hn hE V (e (φ j)) (F (φ j)))
        (coreRestriction hc hm hM hn hE V (e (φ j)) (F (φ j)))) atTop
        (𝓝 (liminf (fun j => energy V (coreRestriction hc hm hM hn hE V (e j) (F j))
          (coreRestriction hc hm hM hn hE V (e j) (F j))) atTop)) ∧
      energy V f f ≤ liminf (fun j => energy V (coreRestriction hc hm hM hn hE V (e j) (F j))
        (coreRestriction hc hm hM hn hE V (e j) (F j))) atTop ∧
      ‖scalarMap V f‖ = 1 ∧ (∫ z, scalarMap V f z ∂V.measure) = 0 := by
  obtain ⟨B, hB, hb⟩ := hbound
  have hPo : ∀ z ∈ CorePotential.core n, 0 ≤ E z := fun z hz => hP z (subset_closure hz)
  obtain ⟨f, φ, hφ, hf, henergy, hle⟩ := core_compactness hc hm hM hn hE V ha hscale he hPo e heℓ F hB hb
  have hmass := unnormalized_wing_mass_vanishing hc hm hM hn hE e heℓ hEV he hP F
    ⟨B, hB, Eventually.of_forall hb⟩
  have hmassφ := hmass.comp hφ.tendsto_atTop
  have heφ := heℓ.comp hφ.tendsto_atTop
  have hnorm := core_limit_unit hc hm hM hn hE V ha hscale he hPo (fun j => e (φ j)) heφ
    (fun j => F (φ j)) hmassφ (fun j => hunit (φ j)) hf
  have hmφ : Tendsto (fun j => ∫ z, scalarMap (weight hc hm hM hn hE (e (φ j))) (F (φ j)) z
      ∂probability hc hm hM hn hE (e (φ j))) atTop (𝓝 0) := by
    simpa only [hmean] using (tendsto_const_nhds : Tendsto (fun _ : ℕ => (0 : ℝ)) atTop (𝓝 0))
  exact ⟨f, φ, hφ, hf, henergy, hle, hnorm,
    core_limit_mean hc hm hM hn hE V ha hscale he hPo (fun j => e (φ j)) heφ (fun j => F (φ j)) hmassφ hmφ hf⟩

theorem core_compactness_orthogonal (F G : ∀ j, graph (weight hc hm hM hn hE (e j)))
    (hboundF : ∃ B : ℝ, 0 ≤ B ∧ ∀ j,
      (∫ z, scalarMap (weight hc hm hM hn hE (e j)) (F j) z ^ 2 ∂probability hc hm hM hn hE (e j)) ≤ B ∧
      (∫ z, ‖gradientMap (weight hc hm hM hn hE (e j)) (F j) z‖ ^ 2 ∂probability hc hm hM hn hE (e j)) ≤ B)
    (hboundG : ∃ B : ℝ, 0 ≤ B ∧ ∀ j,
      (∫ z, scalarMap (weight hc hm hM hn hE (e j)) (G j) z ^ 2 ∂probability hc hm hM hn hE (e j)) ≤ B ∧
      (∫ z, ‖gradientMap (weight hc hm hM hn hE (e j)) (G j) z‖ ^ 2 ∂probability hc hm hM hn hE (e j)) ≤ B)
    (hunitF : ∀ j, (∫ z, scalarMap (weight hc hm hM hn hE (e j)) (F j) z ^ 2 ∂probability hc hm hM hn hE (e j)) = 1)
    (hunitG : ∀ j, (∫ z, scalarMap (weight hc hm hM hn hE (e j)) (G j) z ^ 2 ∂probability hc hm hM hn hE (e j)) = 1)
    (hmeanF : ∀ j, (∫ z, scalarMap (weight hc hm hM hn hE (e j)) (F j) z ∂probability hc hm hM hn hE (e j)) = 0)
    (hmeanG : ∀ j, (∫ z, scalarMap (weight hc hm hM hn hE (e j)) (G j) z ∂probability hc hm hM hn hE (e j)) = 0)
    (horth : Tendsto (fun j => ∫ z, scalarMap (weight hc hm hM hn hE (e j)) (F j) z *
      scalarMap (weight hc hm hM hn hE (e j)) (G j) z ∂probability hc hm hM hn hE (e j)) atTop (𝓝 0)) :
    ∃ f g : graph V, ∃ φ : ℕ → ℕ, StrictMono φ ∧
      Tendsto (fun j => scalarMap V (coreRestriction hc hm hM hn hE V (e (φ j)) (F (φ j)))) atTop (𝓝 (scalarMap V f)) ∧
      Tendsto (fun j => scalarMap V (coreRestriction hc hm hM hn hE V (e (φ j)) (G (φ j)))) atTop (𝓝 (scalarMap V g)) ∧
      ‖scalarMap V f‖ = 1 ∧ ‖scalarMap V g‖ = 1 ∧
      (∫ z, scalarMap V f z ∂V.measure) = 0 ∧ (∫ z, scalarMap V g z ∂V.measure) = 0 ∧
      inner ℝ (scalarMap V f) (scalarMap V g) = 0 := by
  obtain ⟨f, φ, hφ, hf, _, _, hnf, hmf⟩ := core_compactness_unit hc hm hM hn hE V ha hscale hEV he hP e heℓ F hboundF hunitF hmeanF
  obtain ⟨BG, hBG, hbG⟩ := hboundG
  obtain ⟨g, ψ, hψ, hg, _, _, hng, hmg⟩ := core_compactness_unit hc hm hM hn hE V ha hscale hEV he hP
    (fun j => e (φ j)) (heℓ.comp hφ.tendsto_atTop) (fun j => G (φ j))
    ⟨BG, hBG, fun j => hbG (φ j)⟩ (fun j => hunitG (φ j)) (fun j => hmeanG (φ j))
  have hk := hφ.comp hψ
  have hfk := hf.comp hψ.tendsto_atTop
  have hF := unnormalized_wing_mass_vanishing hc hm hM hn hE e heℓ hEV he hP F
    (by obtain ⟨B, hB, hb⟩ := hboundF; exact ⟨B, hB, Eventually.of_forall hb⟩)
  have hG := unnormalized_wing_mass_vanishing hc hm hM hn hE e heℓ hEV he hP G
    ⟨BG, hBG, Eventually.of_forall hbG⟩
  refine ⟨f, g, φ ∘ ψ, hk, hfk, hg, hnf, hng, hmf, hmg, ?_⟩
  exact core_limit_pairing hc hm hM hn hE V ha hscale he (fun z hz => hP z (subset_closure hz))
    (fun j => e ((φ ∘ ψ) j)) (heℓ.comp hk.tendsto_atTop)
    (fun j => F ((φ ∘ ψ) j)) (fun j => G ((φ ∘ ψ) j))
    (hF.comp hk.tendsto_atTop) (hG.comp hk.tendsto_atTop) (horth.comp hk.tendsto_atTop) hfk hg

end HotSpots.Wing
