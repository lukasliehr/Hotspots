import HotSpots.Core.Detector.DetectorMixtures
import HotSpots.Core.Detector.DetectorGaussian

/-! The complete quantitative detector lemma for the actual mixtures. -/

noncomputable section
set_option autoImplicit false
open MeasureTheory ProbabilityTheory Set
open scoped NNReal ContDiff

namespace HotSpots.Detector

def width (astar δ : ℝ) : ℝ :=
  radius (mixtureFloor (varianceLower δ)) (slopeBound (varianceLower δ)) astar

theorem width_conditions (astar : ℝ) {δ : ℝ} (hδ : 0 < δ) :
    0 < width astar δ ∧ width astar δ < 1 / 2 ∧
      slopeBound (varianceLower δ) * width astar δ * (1 + (astar⁻¹) ^ 2) ≤
        mixtureFloor (varianceLower δ) / 6 :=
  radius_conditions (mixtureFloor_pos _) (slopeBound_pos (varianceLower_pos hδ))

def testFunction (astar δ : ℝ) (hδ : 0 < δ) : ℝ → ℝ :=
  antisymmetric (omega (width astar δ) (width_conditions astar hδ).1)

theorem testFunction_properties (astar : ℝ) {δ : ℝ} (hδ : 0 < δ) :
    testFunction astar δ hδ ≠ 0 ∧ ContDiff ℝ ∞ (testFunction astar δ hδ) ∧
      HasCompactSupport (testFunction astar δ hδ) ∧
      tsupport (testFunction astar δ hδ) ⊆ Ioo (1 - width astar δ) (1 + width astar δ) := by
  have ha := (width_conditions astar hδ).1
  exact ⟨detector_nonzero _ ha, antisymmetric_contDiff (omega_contDiff _ ha),
    antisymmetric_compactSupport ha (omega_tsupport _ ha),
    antisymmetric_tsupport_open ha (omega_tsupport _ ha)⟩

theorem testFunction_clipped {astar δ : ℝ} (hstar : 0 < astar) (hδ : 0 < δ)
    {n : ℕ} (hn : 0 < n) {t : ℝ} (ht : δ ≤ t) (y : Space n)
    (hy : ‖y‖ ^ 2 = 4 * (n : ℝ)) {α : ℝ} (hα : α ∈ Icc astar (3 / 4)) :
    mixtureFloor (varianceLower δ) / 6 ≤
      ∫ r, testFunction astar δ hδ (Clipping.scalar α r) * ouMixture t y r := by
  have ha := width_conditions astar hδ
  have hp := ouMixture_bounds hδ hn ht y hy
  exact clipped_expectation_positive (mixtureFloor_pos _).le
    (slopeBound_pos (varianceLower_pos hδ)).le ha.1 ha.2.1 hstar hα
    (mixture_continuous _ _) hp.1 hp.2.2 ha.2.2

theorem testFunction_gaussian (astar : ℝ) {δ : ℝ} (hδ : 0 < δ) {v : ℝ≥0}
    (hv : v ∈ Icc (1 / 2) 1) :
    (∫ r, testFunction astar δ hδ r ∂gaussianReal 0 v) ≤ -gaussianMargin (width astar δ) :=
  gaussian_expectation_negative (width_conditions astar hδ).1 hv.1 hv.2

/-- The full written detector obligation. All constants and the detector above are explicit,
and both expectation inequalities refer to the actual densities in the statement. -/
theorem quantitative_detector {astar δ : ℝ}
    (hstar : astar ∈ Ioo 0 (3 / 4)) (hδ : δ ∈ Ioo 0 (1 / 4)) :
    ∃ c₁ L : ℝ, 0 < c₁ ∧ 0 < L ∧
      (∀ (n : ℕ), 0 < n → ∀ t ∈ Icc δ (1 / 2), ∀ y : Space n,
        ‖y‖ ^ 2 = 4 * (n : ℝ) →
          c₁ ≤ ouMixture t y 1 ∧ ∀ r, |deriv (ouMixture t y) r| ≤ L) ∧
      ∃ a ∈ Ioo (0 : ℝ) (1 / 2), ∃ f : ℝ → ℝ,
        f ≠ 0 ∧ ContDiff ℝ ∞ f ∧ HasCompactSupport f ∧ tsupport f ⊆ Ioo (1 - a) (1 + a) ∧
        ∃ c₀ β : ℝ, 0 < c₀ ∧ 0 < β ∧
          (∀ (n : ℕ), 0 < n → ∀ t ∈ Icc δ (1 / 2), ∀ y : Space n,
            ‖y‖ ^ 2 = 4 * (n : ℝ) → ∀ α ∈ Icc astar (3 / 4),
              c₀ ≤ ∫ r, f (Clipping.scalar α r) * ouMixture t y r) ∧
          (∀ v ∈ Icc (1 / 2 : ℝ≥0) 1, (∫ r, f r ∂gaussianReal 0 v) ≤ -β) := by
  have ha := width_conditions astar hδ.1
  refine ⟨mixtureFloor (varianceLower δ), slopeBound (varianceLower δ), mixtureFloor_pos _,
    slopeBound_pos (varianceLower_pos hδ.1), ?_, width astar δ, ⟨ha.1, ha.2.1⟩,
    testFunction astar δ hδ.1, ?_⟩
  · intro n hn t ht y hy
    have h := ouMixture_bounds hδ.1 hn ht.1 y hy
    exact ⟨h.1, h.2.1⟩
  · have hf := testFunction_properties astar hδ.1
    refine ⟨hf.1, hf.2.1, hf.2.2.1, hf.2.2.2,
      mixtureFloor (varianceLower δ) / 6, gaussianMargin (width astar δ),
      div_pos (mixtureFloor_pos _) (by norm_num), gaussianMargin_pos ha.1, ?_, ?_⟩
    · intro n hn t ht y hy α hα
      exact testFunction_clipped hstar.1 hδ.1 hn ht.1 y hy hα
    · intro v hv
      exact testFunction_gaussian astar hδ.1 hv

end HotSpots.Detector
