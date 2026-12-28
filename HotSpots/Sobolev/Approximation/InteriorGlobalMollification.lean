import HotSpots.Heat.Continuity.ConvexNonnegativeDensity
import HotSpots.Regularity.DifferenceQuotients.WeakSupportLocality
import HotSpots.Sobolev.Calculus.FixedMultiplierLimits
import HotSpots.Sobolev.Calculus.LocalC1Multiplier
import HotSpots.Sobolev.Calculus.SmoothMultiplier

/-! Compact interior weak pairs have actual global zero extensions and a
global smooth compact approximation of both components. -/
noncomputable section
set_option autoImplicit false
open MeasureTheory Set Filter Metric
open scoped Topology ContDiff Convolution

namespace HotSpots.Mollification
variable {d : ℕ} {D F : Set (Space d)} {f : Space d → ℝ} {G : Space d → Space d}

theorem interior_zero_extension (hD : IsOpen D) (hb : Bornology.IsBounded D)
    (hF : IsCompact F) (hFD : F ⊆ D) (hf : HasH1Gradient D f G)
    (hz : ∀ᵐ x ∂volume.restrict D, x ∉ F → f x = 0) :
    HasH1Gradient univ (D.indicator f) (D.indicator G) :=
  hf.extend_of_scalar_support hD (subset_univ _) hD hb
    (fun _ hx => hx.2) hF hFD hz

theorem global_mollification (hD : IsOpen D) (hb : Bornology.IsBounded D)
    (hf : HasH1Gradient univ (D.indicator f) (D.indicator G)) :
    ∃ (u : ℕ → Space d → ℝ)
      (hu : ∀ n, HasH1Gradient univ (u n) (gradient (u n))),
      (∀ n, ContDiff ℝ ∞ (u n) ∧ HasCompactSupport (u n)) ∧
      Tendsto (fun n => ∫ x, ‖u n x - D.indicator f x‖ ^ 2) atTop (𝓝 0) ∧
      Tendsto (fun n => ∫ x, ‖gradient (u n) x - D.indicator G x‖ ^ 2) atTop (𝓝 0) ∧
      ((∀ᵐ x ∂volume.restrict D, 0 ≤ f x) → ∀ n x, 0 ≤ u n x) := by
  let k : ℕ → ProbabilityKernel d := fun n => ProbabilityKernel.ofBump (bump d n)
  have hrad n : tsupport (k n) ⊆ closedBall (0 : Space d) (bump d n).rOut := by
    rw [ProbabilityKernel.ofBump_tsupport]
  have hk n : ContDiff ℝ ∞ (k n) := (bump d n).contDiff_normed
  have hkc n : HasCompactSupport (k n) := (bump d n).hasCompactSupport_normed
  let u := fun n => mollify univ (k n) (D.indicator f)
  have hs n : ContDiff ℝ ∞ (u n) :=
    mollify_contDiff MeasurableSet.univ hf.1 (hk n) (hkc n)
  have hc n : HasCompactSupport (u n) := by
    change HasCompactSupport (mollify univ (k n) (D.indicator f))
    rw [mollify_eq_convolution]
    simp only [indicator_univ]
    exact (hkc n).convolution (ContinuousLinearMap.lsmul ℝ ℝ)
      (zeroExtension_compactSupport hb f)
  have hu n : HasH1Gradient univ (u n) (gradient (u n)) :=
    hasH1Gradient_test (hs n) (hc n)
  refine ⟨u, hu, fun n => ⟨hs n, hc n⟩, ?_, ?_, ?_⟩
  · simpa only [Measure.restrict_univ] using
      scalar_error_tendsto k _ (bump_rOut_tendsto d) hrad
        MeasurableSet.univ MeasurableSet.univ (subset_refl _) hf.1
  · simpa only [Measure.restrict_univ] using
      gradient_error_tendsto k _ (bump_rOut_tendsto d) hrad hk hkc
        MeasurableSet.univ MeasurableSet.univ (show (0 : ℝ) < 1 by norm_num)
        (fun _ _ => subset_univ _) hf
  · intro hp n x
    apply mollify_nonnegative MeasurableSet.univ (k n) _ x
    simp only [Measure.restrict_univ]
    have hp' := (ae_restrict_iff' hD.measurableSet).mp hp
    filter_upwards [hp'] with y hy
    by_cases hyD : y ∈ D
    · simpa only [indicator_of_mem hyD] using hy hyD
    · simp [hyD]

end HotSpots.Mollification
