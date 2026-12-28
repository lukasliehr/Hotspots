import HotSpots.Core.SpectralGap.ConditionalL2Bound

/-! Conditional averaging respects actual almost-everywhere classes and
is linear on L2 cylinder inputs. -/

noncomputable section
set_option autoImplicit false
open MeasureTheory Set Filter
open scoped ENNReal

namespace HotSpots.ConditionalKernel

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

theorem average_congr (A ε a : ℝ) {f g : ℝ → E}
    (h : f =ᵐ[volume.restrict (Ioo 0 A)] g) : average A ε a f = average A ε a g :=
  integral_congr_ae (h.mono (fun x hx => congrArg (fun v => rho A ε a x • v) hx))

theorem average_add {A : ℝ} (hA : 0 < A) (ε a : ℝ) {f g : ℝ → E}
    (hf : MemLp f 2 (volume.restrict (Ioo 0 A))) (hg : MemLp g 2 (volume.restrict (Ioo 0 A))) :
    average A ε a (fun x => f x + g x) = average A ε a f + average A ε a g := by
  have hfi := ((conditionalMeasure_memLp_iff hA ε a f 2).mpr hf).integrable (by norm_num : (1 : ℝ≥0∞) ≤ 2)
  have hgi := ((conditionalMeasure_memLp_iff hA ε a g 2).mpr hg).integrable (by norm_num : (1 : ℝ≥0∞) ≤ 2)
  rw [← conditionalMeasure_integral hA ε a (fun x => f x + g x), integral_add hfi hgi,
    conditionalMeasure_integral, conditionalMeasure_integral]

theorem average_smul (A ε a c : ℝ) (f : ℝ → E) :
    average A ε a (fun x => c • f x) = c • average A ε a f := by
  unfold average
  rw [← integral_smul]
  apply integral_congr_ae
  exact Eventually.of_forall (fun x => smul_comm _ _ _)

variable {n : ℕ} {A ε b R : ℝ} {B : Set (Space n)}
  (hA : 0 < A) (hε : 0 ≤ ε) (ho : IsOpen B) (a : Space n → ℝ)
  (hc : ContinuousOn a B) (ha : ∀ y ∈ B, a y ∈ Icc 2 b) (hR : ∀ y ∈ B, ‖y‖ ≤ R)
  (hn : B.Nonempty)
  [IsFiniteMeasure (volume.restrict (Cylinder.domain A B))]
  [IsFiniteMeasure (volume.restrict B)]

theorem probability_fiberAverage_congr {F G : Space (n + 1) → E}
    (h : F =ᵐ[(jointProbability hA hε ho a hc ha hR hn).measure] G) :
    fiberAverage A ε a F =ᵐ[(marginalProbability hA hε ho a hc ha hR hn).measure] fiberAverage A ε a G := by
  apply (marginalProbability hA hε ho a hc ha hR hn).ae_iff.mpr
  filter_upwards [Cylinder.weighted_ae_sections (jointProbability hA hε ho a hc ha hR hn) h] with y hy
  exact average_congr A ε (a y) hy

theorem probability_fiberAverage_add {F G : Space (n + 1) → E}
    (hF : MemLp F 2 (jointProbability hA hε ho a hc ha hR hn).measure)
    (hG : MemLp G 2 (jointProbability hA hε ho a hc ha hR hn).measure) :
    fiberAverage A ε a (fun z => F z + G z) =ᵐ[(marginalProbability hA hε ho a hc ha hR hn).measure]
      (fun y => fiberAverage A ε a F y + fiberAverage A ε a G y) := by
  apply (marginalProbability hA hε ho a hc ha hR hn).ae_iff.mpr
  filter_upwards [Cylinder.weighted_memLp_sections (jointProbability hA hε ho a hc ha hR hn) hF,
    Cylinder.weighted_memLp_sections (jointProbability hA hε ho a hc ha hR hn) hG] with y hFy hGy
  exact average_add hA ε (a y) hFy hGy

end HotSpots.ConditionalKernel
