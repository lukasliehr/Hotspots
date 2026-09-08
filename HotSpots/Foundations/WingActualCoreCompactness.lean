import HotSpots.Foundations.WingCoreCompactness
import HotSpots.Foundations.WingActualOddRayleigh

/-! All core compactness conclusions for the actual constructed shifted extension. -/

noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 800000
open MeasureTheory Set Filter
open scoped NNReal Topology ContDiff

namespace HotSpots.Wing
open WeightedSobolev

variable {n : ℕ} {c m : ℝ} (hc : 0 ≤ c) (hm : 0 < m)
  (hM : ∀ y : Space n, ‖y‖ ≤ 3 * Real.sqrt n → 4 * excessSum c y ≤ m ^ 2)
  (hn : 0 < n) {E : Space (n + 1) → ℝ} {K : ℝ≥0} (hE : LipschitzWith K E)
  (V : Weight (CorePotential.core n))

/-- The three conclusions use the actual full graphs and their actual core restrictions. -/
structure CoreCompactness : Prop where
  compact (e : ℕ → ℝ) (heℓ : Tendsto e atTop atTop)
    (F : ∀ j, graph (weight hc hm hM hn hE (e j))) {B : ℝ} (hB : 0 ≤ B)
    (hbound : ∀ j,
      (∫ z, scalarMap (weight hc hm hM hn hE (e j)) (F j) z ^ 2 ∂probability hc hm hM hn hE (e j)) ≤ B ∧
      (∫ z, ‖gradientMap (weight hc hm hM hn hE (e j)) (F j) z‖ ^ 2 ∂probability hc hm hM hn hE (e j)) ≤ B) :
    ∃ u : graph V, ∃ φ : ℕ → ℕ, StrictMono φ ∧
      Tendsto (fun j => scalarMap V (coreRestriction hc hm hM hn hE V (e (φ j)) (F (φ j)))) atTop (𝓝 (scalarMap V u)) ∧
      Tendsto (fun j => energy V (coreRestriction hc hm hM hn hE V (e (φ j)) (F (φ j)))
        (coreRestriction hc hm hM hn hE V (e (φ j)) (F (φ j)))) atTop
        (𝓝 (liminf (fun j => energy V (coreRestriction hc hm hM hn hE V (e j) (F j))
          (coreRestriction hc hm hM hn hE V (e j) (F j))) atTop)) ∧
      energy V u u ≤ liminf (fun j => energy V (coreRestriction hc hm hM hn hE V (e j) (F j))
        (coreRestriction hc hm hM hn hE V (e j) (F j))) atTop
  unit (e : ℕ → ℝ) (heℓ : Tendsto e atTop atTop)
    (F : ∀ j, graph (weight hc hm hM hn hE (e j)))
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
      ‖scalarMap V f‖ = 1 ∧ (∫ z, scalarMap V f z ∂V.measure) = 0
  orthogonal (e : ℕ → ℝ) (heℓ : Tendsto e atTop atTop)
    (F G : ∀ j, graph (weight hc hm hM hn hE (e j)))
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
      inner ℝ (scalarMap V f) (scalarMap V g) = 0

theorem coreCompactness [IsProbabilityMeasure V.measure] {a : ℝ} (ha : 0 < a)
    (hscale : coreDensity E =ᵐ[volume.restrict (CorePotential.core n)] (fun z => a * (V.density z : ℝ)))
    (hEV : ConvexOn ℝ univ E) (he : ∀ z, E (Cylinder.reflection n z) = E z)
    (hP : ∀ z ∈ closure (CorePotential.core n), 0 ≤ E z) :
    CoreCompactness hc hm hM hn hE V :=
  ⟨core_compactness hc hm hM hn hE V ha hscale he (fun z hz => hP z (subset_closure hz)),
    core_compactness_unit hc hm hM hn hE V ha hscale hEV he hP,
    core_compactness_orthogonal hc hm hM hn hE V ha hscale hEV he hP⟩

omit V in
theorem shifted_core_compactness {D b : ℝ} (hD : 0 < D)
    {ψ : ℝ → ℝ} (hψ : ContDiff ℝ 1 ψ) (hb : 2 ≤ b) (β : ℝ) {s : ℝ}
    (hEV : ConvexOn ℝ univ E) (he : ∀ z, E (Cylinder.reflection n z) = E z)
    (hshift : ∀ z ∈ closure (CorePotential.core n),
      E z = CorePotential.potential ψ β GaussianStatistics.baselineExcess b D z + s)
    (hP : ∀ z ∈ closure (CorePotential.core n), 0 ≤ E z) :
    CoreCompactness hc hm hM hn hE (CoreParity.probability hD hψ hb β hn) := by
  obtain ⟨a, ha, hscale⟩ := CoreParity.shifted_core_density_scale hn hD hψ hb β hshift
  exact coreCompactness hc hm hM hn hE _ ha hscale hEV he hP

end HotSpots.Wing

namespace HotSpots.Wing

theorem actual_wing_core_compactness {ψ : ℝ → ℝ} (hψ : ContDiff ℝ ∞ ψ)
    (hcompact : HasCompactSupport ψ) (β : ℝ) {b D : ℝ} (hb : 2 ≤ b)
    {n : ℕ} (hn : 0 < n)
    (hstrong : (CoreParameter.K₁ ψ β GaussianStatistics.baselineExcess b) ^ 2 / 2 < D)
    (hN : 5 * CoreParameter.K₂ ψ β GaussianStatistics.baselineExcess b ≤ (n : ℝ))
    {c m : ℝ} (hc : 0 < c) (hm : 0 < m)
    (hM : ∀ y : Space n, ‖y‖ ≤ 3 * Real.sqrt n → 4 * excessSum c y ≤ m ^ 2) :
    let hD := CoreParity.diffusion_pos hstrong
    ∃ K : ℝ≥0, ∃ E : Space (n + 1) → ℝ, ∃ s : ℝ, ∃ hE : LipschitzWith K E,
      ConvexOn ℝ univ E ∧ (∀ z, E (Cylinder.reflection n z) = E z) ∧
      (∀ z ∈ closure (CorePotential.core n), E z = CorePotential.potential ψ β GaussianStatistics.baselineExcess b D z + s) ∧
      (∀ z ∈ neighborhood n m, 1 ≤ E z) ∧
      CoreCompactness hc.le hm hM hn hE (CoreParity.probability hD (hψ.of_le (by simp)) hb β hn) := by
  obtain ⟨K, E, s, hE, hV, hR, hA, hP⟩ := shifted_core_extension hψ hcompact β
    GaussianStatistics.baselineExcess hb hn hstrong hN m
  exact ⟨K, E, s, hE, hV, hR, hA, hP,
    shifted_core_compactness hc.le hm hM hn hE (CoreParity.diffusion_pos hstrong) (hψ.of_le (by simp)) hb β hV hR hA
      (fun z hz => (by norm_num : (0 : ℝ) ≤ 1).trans (hP z (core_subset_wing_neighborhood hn hm hz)))⟩

end HotSpots.Wing
