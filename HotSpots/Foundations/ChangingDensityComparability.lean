import HotSpots.Foundations.DensityPerturbation

/-! Actual L2 equivalence and bounds for densities between one half and three halves. -/

noncomputable section
set_option autoImplicit false
open MeasureTheory Set Filter
open scoped Topology NNReal ENNReal

namespace HotSpots.DensityPerturbation

variable {α : Type*} [MeasurableSpace α] {μ : Measure α}
  (r : α → ℝ≥0) (hr : AEMeasurable r μ) {δ : ℝ}
  (hclose : ∀ᵐ x ∂μ, |(r x : ℝ) - 1| ≤ δ) (hsmall : δ ≤ 1 / 2)

def comparableWeight : BoundedWeight μ where
  density := r
  measurable := hr
  lower := 1 / 2
  upper := 3 / 2
  lower_pos := by norm_num
  lower_bound := by
    filter_upwards [bounds r hclose] with x hx
    have h : (1 / 2 : ℝ) ≤ (r x : ℝ) := by linarith [hx.1]
    exact_mod_cast h
  upper_bound := by
    filter_upwards [bounds r hclose] with x hx
    have h : (r x : ℝ) ≤ (3 / 2 : ℝ) := by linarith [hx.2]
    exact_mod_cast h

theorem comparableWeight_measure : (comparableWeight r hr hclose hsmall).measure = measure (μ := μ) r := rfl

include hr hclose hsmall in
theorem memLp_iff_of_small {E : Type*} [NormedAddCommGroup E] {p : ℝ≥0∞} {f : α → E} :
    MemLp f p (measure (μ := μ) r) ↔ MemLp f p μ :=
  (comparableWeight r hr hclose hsmall).memLp_iff

include hr hclose hsmall in
theorem norm_transfer {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    (f : Lp E 2 (measure (μ := μ) r)) :
    ∃ hf : MemLp (f : α → E) 2 μ, ‖hf.toLp f‖ ^ 2 ≤ 2 * ‖f‖ ^ 2 := by
  let W := comparableWeight r hr hclose hsmall
  let hf : MemLp (f : α → E) 2 μ := (memLp_iff_of_small r hr hclose hsmall).mp (Lp.memLp f)
  refine ⟨hf, ?_⟩
  have he : W.fromBase E (hf.toLp f) = f := by
    apply Lp.ext
    exact (W.fromBase_ae E (hf.toLp f)).trans (W.absolutelyContinuous.ae_eq hf.coeFn_toLp)
  have h := W.lower_mul_norm_sq_le (hf.toLp f)
  rw [he] at h
  have hl : (W.lower : ℝ) = 1 / 2 := by norm_num [W, comparableWeight]
  rw [hl] at h
  calc
    _ = 2 * ((1 / 2 : ℝ) * ‖hf.toLp (f : α → E)‖ ^ 2) := by ring
    _ ≤ _ := mul_le_mul_of_nonneg_left h (by norm_num : (0 : ℝ) ≤ 2)

theorem eventual_comparability {ι E : Type*} {l : Filter ι}
    [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    (r : ι → α → ℝ≥0) (hr : ∀ i, AEMeasurable (r i) μ) {δ : ι → ℝ}
    (hd : Tendsto δ l (𝓝 0))
    (hclose : ∀ᶠ i in l, ∀ᵐ x ∂μ, |(r i x : ℝ) - 1| ≤ δ i) :
    ∀ᶠ i in l, ∀ f : Lp E 2 (measure (μ := μ) (r i)),
        ∃ hf : MemLp (f : α → E) 2 μ, ‖hf.toLp f‖ ^ 2 ≤ 2 * ‖f‖ ^ 2 := by
  filter_upwards [hclose, hd.eventually (gt_mem_nhds (by norm_num : (0 : ℝ) < 1 / 2))] with i hi hdi
  intro f
  exact norm_transfer (r i) (hr i) hi hdi.le f

theorem boundedness_transfer {ι E : Type*} {l : Filter ι}
    [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    (r : ι → α → ℝ≥0) (hr : ∀ i, AEMeasurable (r i) μ) {δ : ι → ℝ}
    (hd : Tendsto δ l (𝓝 0))
    (hclose : ∀ᶠ i in l, ∀ᵐ x ∂μ, |(r i x : ℝ) - 1| ≤ δ i)
    (f : ∀ i, Lp E 2 (measure (μ := μ) (r i))) {B : ℝ}
    (hB : ∀ᶠ i in l, ‖f i‖ ^ 2 ≤ B) :
    ∀ᶠ i in l, ∃ hf : MemLp (f i : α → E) 2 μ, ‖hf.toLp (f i)‖ ^ 2 ≤ 2 * B := by
  filter_upwards [eventual_comparability (E := E) r hr hd hclose, hB] with i hi hBi
  obtain ⟨hf, hnorm⟩ := hi (f i)
  exact ⟨hf, hnorm.trans (by linarith)⟩

end HotSpots.DensityPerturbation
