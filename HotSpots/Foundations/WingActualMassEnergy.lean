import HotSpots.Foundations.WingMassVanishing
import HotSpots.Foundations.WingShiftedExtension

/-! All three mass-control conclusions for the constructed shifted core extension. -/

noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 800000
open MeasureTheory Set Filter Metric
open scoped NNReal ContDiff Topology

namespace HotSpots.Wing
open Cylinder WeightedSobolev

theorem actual_wing_mass_energy {ψ : ℝ → ℝ} (hψ : ContDiff ℝ ∞ ψ)
    (hcompact : HasCompactSupport ψ) (β d : ℝ) {b D : ℝ} (hb : 2 ≤ b)
    {n : ℕ} (hn : 0 < n) (hD : (CoreParameter.K₁ ψ β d b) ^ 2 / 2 < D)
    (hN : 5 * CoreParameter.K₂ ψ β d b ≤ (n : ℝ)) {c m : ℝ} (hc : 0 < c) (hm : 0 < m)
    (hM : ∀ y : Space n, ‖y‖ ≤ 3 * Real.sqrt n → 4 * excessSum c y ≤ m ^ 2) :
    ∃ K : ℝ≥0, ∃ E : Space (n + 1) → ℝ, ∃ s : ℝ, ∃ hE : LipschitzWith K E,
      ConvexOn ℝ univ E ∧ (∀ z, E (reflection n z) = E z) ∧
      (∀ z ∈ closure (CorePotential.core n), E z = CorePotential.potential ψ β d b D z + s) ∧
      (∀ z ∈ neighborhood n m, 1 ≤ E z) ∧
      (∃ C : ℝ, 0 < C ∧ ∀ ell : ℝ, 0 < ell → C / Real.sqrt ell < length m →
        ∀ F : graph (weight hc.le hm hM hn hE ell),
          scalarMass hc.le hm hM hn hE ell F (outerDomain n m) ≤
            ((2 * C + 12) / Real.sqrt ell) * traceMass hc.le hm hM hn hE ell F +
            ((C ^ 2 + 12 * C + 2) / ell) * axialEnergyOn hc.le hm hM hn hE ell F (outerDomain n m)) ∧
      (∀ ell wm wp : ℝ, 0 < wm →
        (∀ z ∈ closure (CorePotential.core n), wm ≤ coreDensity E z ∧ coreDensity E z ≤ wp) →
        ∀ F : graph (weight hc.le hm hM hn hE ell),
          traceMass hc.le hm hM hn hE ell F ≤ (wp / wm) *
            ((2 / 4 : ℝ) * (∫ z in CorePotential.core n, coreDensity E z * scalarMap (weight hc.le hm hM hn hE ell) F z ^ 2) +
              (8 * 4 : ℝ) * ∫ z in CorePotential.core n, coreDensity E z * axial n (gradientMap (weight hc.le hm hM hn hE ell) F z) ^ 2)) ∧
      (∀ F : ∀ ell : ℝ, graph (weight hc.le hm hM hn hE ell),
        (∃ B : ℝ, 0 ≤ B ∧ ∀ᶠ ell : ℝ in atTop,
          (∫ z, scalarMap (weight hc.le hm hM hn hE ell) (F ell) z ^ 2 ∂probability hc.le hm hM hn hE ell) ≤ B ∧
          (∫ z, ‖gradientMap (weight hc.le hm hM hn hE ell) (F ell) z‖ ^ 2 ∂probability hc.le hm hM hn hE ell) ≤ B) →
        Tendsto (fun ell : ℝ => ∫ z in outerDomain n m,
          scalarMap (weight hc.le hm hM hn hE ell) (F ell) z ^ 2 ∂probability hc.le hm hM hn hE ell) atTop (𝓝 0)) := by
  obtain ⟨K, E, s, hE, hV, hR, hA, hP⟩ := shifted_core_extension hψ hcompact β d hb hn hD hN m
  have hPcore : ∀ z ∈ closure (CorePotential.core n), 0 ≤ E z :=
    fun z hz => (by norm_num : (0 : ℝ) ≤ 1).trans (hP z (core_subset_wing_neighborhood hn hm hz))
  exact ⟨K, E, s, hE, hV, hR, hA, hP,
    uniform_wing_mass_energy hc.le hm hM hn hE hV hR hPcore,
    fun ell _ _ hwm hbounds F => core_trace_bound hc.le hm hM hn hE ell hwm hbounds F,
    wing_mass_vanishing hc.le hm hM hn hE hV hR hPcore⟩

end HotSpots.Wing
