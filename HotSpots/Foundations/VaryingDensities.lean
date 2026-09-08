import HotSpots.Foundations.ChangingDensityLimits
import HotSpots.Foundations.ChangingDensityComparability

/-! The varying-density lemma with its actual essential-supremum hypothesis.
The densities need only be measurable and nonnegative, and the conclusion
does not require an extra bound or positivity hypothesis at early indices. -/

noncomputable section
set_option autoImplicit false
open MeasureTheory Set Filter
open scoped Topology NNReal ENNReal

namespace HotSpots.DensityPerturbation

variable {α : Type*} [MeasurableSpace α] {μ : Measure α}

def uniformError (r : α → ℝ≥0) : ℝ≥0∞ :=
  eLpNorm (fun x => (r x : ℝ) - 1) ⊤ μ

theorem uniformError_bound (r : α → ℝ≥0) (hfin : uniformError (μ := μ) r ≠ ∞) :
    ∀ᵐ x ∂μ, |(r x : ℝ) - 1| ≤ (uniformError (μ := μ) r).toReal := by
  filter_upwards [ae_le_eLpNormEssSup (μ := μ) (f := fun x => (r x : ℝ) - 1)] with x hx
  change ‖(r x : ℝ) - 1‖ₑ ≤ uniformError (μ := μ) r at hx
  have h := ENNReal.toReal_mono hfin hx
  simpa only [← ofReal_norm, Real.norm_eq_abs, ENNReal.toReal_ofReal (abs_nonneg _)] using h

variable {ι : Type*} {l : Filter ι}
  (r : ι → α → ℝ≥0) (hr : ∀ i, AEMeasurable (r i) μ)
  (hunif : Tendsto (fun i => uniformError (μ := μ) (r i)) l (𝓝 0))

include hunif in
theorem uniformError_toReal_tendsto :
    Tendsto (fun i => (uniformError (μ := μ) (r i)).toReal) l (𝓝 0) := by
  have h := (ENNReal.tendsto_toReal ENNReal.zero_ne_top).comp hunif
  change Tendsto (fun i => (uniformError (μ := μ) (r i)).toReal) l (𝓝 (ENNReal.toReal 0)) at h
  simpa only [ENNReal.toReal_zero] using h

include hunif in
theorem uniformError_eventual_bound :
    ∀ᶠ i in l, 0 ≤ (uniformError (μ := μ) (r i)).toReal ∧
      ∀ᵐ x ∂μ, |(r i x : ℝ) - 1| ≤ (uniformError (μ := μ) (r i)).toReal := by
  filter_upwards [hunif.eventually (gt_mem_nhds (by simp : (0 : ℝ≥0∞) < ∞))] with i hi
  exact ⟨ENNReal.toReal_nonneg, uniformError_bound (r i) hi.ne⟩

include hr hunif in
theorem uniform_strong_limits [IsProbabilityMeasure μ]
    {f g : ι → Lp ℝ 2 μ} {u v : Lp ℝ 2 μ}
    (hf : Tendsto f l (𝓝 u)) (hg : Tendsto g l (𝓝 v)) :
    Tendsto (fun i => ∫ x, f i x ∂measure (μ := μ) (r i)) l (𝓝 (∫ x, u x ∂μ)) ∧
    Tendsto (fun i => ∫ x, g i x ∂measure (μ := μ) (r i)) l (𝓝 (∫ x, v x ∂μ)) ∧
    Tendsto (fun i => ∫ x, f i x ^ 2 ∂measure (μ := μ) (r i)) l (𝓝 (∫ x, u x ^ 2 ∂μ)) ∧
    Tendsto (fun i => ∫ x, g i x ^ 2 ∂measure (μ := μ) (r i)) l (𝓝 (∫ x, v x ^ 2 ∂μ)) ∧
    Tendsto (fun i => ∫ x, f i x * g i x ∂measure (μ := μ) (r i))
      l (𝓝 (∫ x, u x * v x ∂μ)) := by
  have hd := uniformError_toReal_tendsto r hunif
  have hb := uniformError_eventual_bound r hunif
  exact ⟨changing_mean r hr hd hb hf, changing_mean r hr hd hb hg,
    changing_square r hr hd hb hf, changing_square r hr hd hb hg,
    changing_pairing r hr hd hb hf hg⟩

include hr hunif in
theorem uniform_comparability {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] :
    ∀ᶠ i in l,
      (∀ᵐ x ∂μ, (1 / 2 : ℝ) ≤ (r i x : ℝ) ∧ (r i x : ℝ) ≤ 3 / 2) ∧
      (∀ f : α → E, MemLp f 2 (measure (μ := μ) (r i)) ↔ MemLp f 2 μ) ∧
      (∀ f : Lp E 2 μ,
        (1 / 2 : ℝ) * ‖f‖ ^ 2 ≤ (∫ x, ‖f x‖ ^ 2 ∂measure (μ := μ) (r i)) ∧
        (∫ x, ‖f x‖ ^ 2 ∂measure (μ := μ) (r i)) ≤ (3 / 2 : ℝ) * ‖f‖ ^ 2) := by
  have hd := uniformError_toReal_tendsto r hunif
  filter_upwards [uniformError_eventual_bound r hunif,
    hd.eventually (gt_mem_nhds (by norm_num : (0 : ℝ) < 1 / 2))] with i hi hsmall
  refine ⟨?_, fun f => memLp_iff_of_small (r i) (hr i) hi.2 hsmall.le, ?_⟩
  · filter_upwards [bounds (r i) hi.2] with x hx
    constructor <;> linarith [hx.1, hx.2]
  · intro f
    have h := l2_square_comparison (r i) (hr i) hi.1 hi.2 f
    constructor
    · exact (mul_le_mul_of_nonneg_right (by linarith : (1 / 2 : ℝ) ≤
        1 - (uniformError (μ := μ) (r i)).toReal) (sq_nonneg _)).trans h.1
    · exact h.2.trans (mul_le_mul_of_nonneg_right (by linarith :
        1 + (uniformError (μ := μ) (r i)).toReal ≤ (3 / 2 : ℝ)) (sq_nonneg _))

include hr hunif in
theorem uniform_boundedness {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    (f : ∀ i, Lp E 2 (measure (μ := μ) (r i))) {B : ℝ}
    (hB : ∀ᶠ i in l, ‖f i‖ ^ 2 ≤ B) :
    ∀ᶠ i in l, ∃ hf : MemLp (f i : α → E) 2 μ, ‖hf.toLp (f i)‖ ^ 2 ≤ 2 * B :=
  boundedness_transfer r hr (uniformError_toReal_tendsto r hunif)
    ((uniformError_eventual_bound r hunif).mono fun _ hi => hi.2) f hB

include hr hunif in
theorem uniform_weak_energy [NeBot l] {E : Type*}
    [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    {G : ι → Lp E 2 μ} {g : Lp E 2 μ}
    (hw : Tendsto (fun i => toWeakSpace ℝ (Lp E 2 μ) (G i)) l
      (𝓝 (toWeakSpace ℝ (Lp E 2 μ) g))) :
    (∫⁻ x, ENNReal.ofReal (‖g x‖ ^ 2) ∂μ) ≤
      liminf (fun i => ∫⁻ x, ENNReal.ofReal (‖G i x‖ ^ 2) ∂measure (μ := μ) (r i)) l :=
  weak_energy_liminf_of_weakSpace r hr (uniformError_toReal_tendsto r hunif)
    (uniformError_eventual_bound r hunif) hw

end HotSpots.DensityPerturbation
