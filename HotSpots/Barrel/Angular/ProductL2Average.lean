import HotSpots.Sobolev.Approximation.L2Averaging
import HotSpots.Sobolev.WeakGradient.WeightedMeasure

/-! Fubini defines averaging over a probability fiber on actual L2 classes.
No representative is evaluated on a fixed exceptional fiber. -/

noncomputable section
set_option autoImplicit false
open MeasureTheory Set Filter

namespace HotSpots.ProductAverage

variable {α β E : Type*} [MeasurableSpace α] [MeasurableSpace β]

def average [NormedAddCommGroup E] [NormedSpace ℝ E]
    (ν : Measure β) (F : α × β → E) (x : α) : E := ∫ y, F (x, y) ∂ν

variable [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]
  (μ : Measure α) (ν : Measure β) [SFinite μ] [IsProbabilityMeasure ν]

omit [InnerProductSpace ℝ E] [CompleteSpace E] in
theorem memLp_sections {F : α × β → E} (hF : MemLp F 2 (μ.prod ν)) :
    ∀ᵐ x ∂μ, MemLp (fun y => F (x, y)) 2 ν := by
  filter_upwards [hF.aestronglyMeasurable.prodMk_left, hF.norm.integrable_sq.prod_right_ae] with x hx hi
  exact (memLp_two_iff_integrable_sq_norm hx).mpr hi

omit [CompleteSpace E] [SFinite μ] in
theorem average_congr {F G : α × β → E} (h : F =ᵐ[μ.prod ν] G) :
    average ν F =ᵐ[μ] average ν G := by
  filter_upwards [Measure.ae_ae_of_ae_prod h] with x hx
  exact integral_congr_ae hx

theorem average_jensen_ae {F : α × β → E} (hF : MemLp F 2 (μ.prod ν)) :
    ∀ᵐ x ∂μ, ‖average ν F x‖ ^ 2 ≤ ∫ y, ‖F (x, y)‖ ^ 2 ∂ν := by
  filter_upwards [memLp_sections μ ν hF] with x hx
  exact L2Translation.norm_integral_sq_le hx

theorem average_memLp {F : α × β → E} (hF : MemLp F 2 (μ.prod ν)) :
    MemLp (average ν F) 2 μ := by
  have hm := hF.aestronglyMeasurable.integral_prod_right'
  have hi := hF.norm.integrable_sq.integral_prod_left
  apply (memLp_two_iff_integrable_sq_norm hm).mpr
  apply Integrable.mono' hi (hm.norm.pow 2)
  filter_upwards [average_jensen_ae μ ν hF] with x hx
  simpa only [average, Pi.pow_apply, Real.norm_eq_abs, abs_pow, abs_norm] using hx

theorem average_square_bound {F : α × β → E} (hF : MemLp F 2 (μ.prod ν)) :
    (∫ x, ‖average ν F x‖ ^ 2 ∂μ) ≤ ∫ z, ‖F z‖ ^ 2 ∂μ.prod ν := by
  rw [integral_prod _ hF.norm.integrable_sq]
  exact integral_mono_ae (average_memLp μ ν hF).norm.integrable_sq
    hF.norm.integrable_sq.integral_prod_left (average_jensen_ae μ ν hF)

omit [CompleteSpace E] in
theorem average_add {F G : α × β → E}
    (hF : MemLp F 2 (μ.prod ν)) (hG : MemLp G 2 (μ.prod ν)) :
    average ν (fun z => F z + G z) =ᵐ[μ] (fun x => average ν F x + average ν G x) := by
  filter_upwards [memLp_sections μ ν hF, memLp_sections μ ν hG] with x hx hy
  exact integral_add (hx.integrable (by norm_num)) (hy.integrable (by norm_num))

omit [SFinite μ] [MeasurableSpace α] [CompleteSpace E] [IsProbabilityMeasure ν] in
theorem average_smul (c : ℝ) (F : α × β → E) :
    average ν (fun z => c • F z) = fun x => c • average ν F x := by
  funext x
  exact integral_smul c _

def averageLp (F : Lp E 2 (μ.prod ν)) : Lp E 2 μ :=
  (average_memLp μ ν (Lp.memLp F)).toLp (average ν F)

theorem averageLp_ae (F : Lp E 2 (μ.prod ν)) : averageLp μ ν F =ᵐ[μ] average ν F :=
  (average_memLp μ ν (Lp.memLp F)).coeFn_toLp

theorem averageLp_add (F G : Lp E 2 (μ.prod ν)) :
    averageLp μ ν (F + G) = averageLp μ ν F + averageLp μ ν G := by
  apply Lp.ext
  exact (averageLp_ae μ ν (F + G)).trans
    ((average_congr μ ν (Lp.coeFn_add F G)).trans
      ((average_add μ ν (Lp.memLp F) (Lp.memLp G)).trans
        (((averageLp_ae μ ν F).add (averageLp_ae μ ν G)).symm.trans (Lp.coeFn_add _ _).symm)))

theorem averageLp_smul (c : ℝ) (F : Lp E 2 (μ.prod ν)) :
    averageLp μ ν (c • F) = c • averageLp μ ν F := by
  apply Lp.ext
  filter_upwards [averageLp_ae μ ν (c • F),
    average_congr μ ν (Lp.coeFn_smul c F), averageLp_ae μ ν F,
    Lp.coeFn_smul c (averageLp μ ν F)] with x hx he hf hs
  rw [hx, he, hs]
  change (∫ y, c • F (x, y) ∂ν) = c • averageLp μ ν F x
  rw [integral_smul, hf]
  rfl

theorem averageLp_norm_le (F : Lp E 2 (μ.prod ν)) : ‖averageLp μ ν F‖ ≤ ‖F‖ := by
  apply (sq_le_sq₀ (norm_nonneg _) (norm_nonneg _)).mp
  rw [BoundedWeight.l2_norm_sq_integral, BoundedWeight.l2_norm_sq_integral]
  calc
    _ = ∫ x, ‖average ν F x‖ ^ 2 ∂μ :=
      integral_congr_ae ((averageLp_ae μ ν F).mono fun _ hx => congrArg (fun z => ‖z‖ ^ 2) hx)
    _ ≤ _ := average_square_bound μ ν (Lp.memLp F)

def averageMap : Lp E 2 (μ.prod ν) →L[ℝ] Lp E 2 μ :=
  LinearMap.mkContinuous
    { toFun := averageLp μ ν
      map_add' := averageLp_add μ ν
      map_smul' := fun c F => by simpa using averageLp_smul μ ν c F }
    1 (fun F => by
      change ‖averageLp μ ν F‖ ≤ 1 * ‖F‖
      rw [one_mul]
      exact averageLp_norm_le μ ν F)

theorem averageMap_ae (F : Lp E 2 (μ.prod ν)) : averageMap μ ν F =ᵐ[μ] average ν F :=
  averageLp_ae μ ν F

theorem averageMap_norm_le (F : Lp E 2 (μ.prod ν)) : ‖averageMap μ ν F‖ ≤ ‖F‖ :=
  averageLp_norm_le μ ν F

end HotSpots.ProductAverage
