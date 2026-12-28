import HotSpots.Sobolev.WeakGradient.WeightedSobolev

/-! Construct a bounded positive weight from an actual real density and
proved bounds, retaining its exact real integral formula. -/

noncomputable section
set_option autoImplicit false
open MeasureTheory Set Filter

namespace HotSpots.BoundedWeight

variable {α : Type*} [MeasurableSpace α] {μ : Measure α}

def ofReal (f : α → ℝ) (hf : AEMeasurable f μ) {m M : ℝ} (hm : 0 < m)
    (hlo : ∀ᵐ x ∂μ, m ≤ f x) (hhi : ∀ᵐ x ∂μ, f x ≤ M) : BoundedWeight μ where
  density x := Real.toNNReal (f x)
  measurable := measurable_real_toNNReal.comp_aemeasurable hf
  lower := ⟨m, hm.le⟩
  upper := Real.toNNReal M
  lower_pos := hm
  lower_bound := by
    filter_upwards [hlo] with x hx
    exact (Real.le_toNNReal_iff_coe_le (hm.le.trans hx)).mpr hx
  upper_bound := hhi.mono (fun _ hx => Real.toNNReal_mono hx)

theorem ofReal_density (f : α → ℝ) (hf : AEMeasurable f μ) {m M : ℝ} (hm : 0 < m)
    (hlo : ∀ᵐ x ∂μ, m ≤ f x) (hhi : ∀ᵐ x ∂μ, f x ≤ M) :
    (fun x => ((ofReal f hf hm hlo hhi).density x : ℝ)) =ᵐ[μ] f := by
  filter_upwards [hlo] with x hx
  exact Real.coe_toNNReal _ (hm.le.trans hx)

theorem ofReal_integral {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (f : α → ℝ) (hf : AEMeasurable f μ) {m M : ℝ} (hm : 0 < m)
    (hlo : ∀ᵐ x ∂μ, m ≤ f x) (hhi : ∀ᵐ x ∂μ, f x ≤ M) (F : α → E) :
    (∫ x, F x ∂(ofReal f hf hm hlo hhi).measure) = ∫ x, f x • F x ∂μ := by
  rw [integral_density]
  apply integral_congr_ae
  filter_upwards [ofReal_density f hf hm hlo hhi] with x hx
  rw [hx]

end HotSpots.BoundedWeight

namespace HotSpots.WeightedSobolev

def continuousDensityWeight {d : ℕ} {K : Set (Space d)} (hK : MeasurableSet K)
    (f : Space d → ℝ) (hf : ContinuousOn f K) {m M : ℝ} (hm : 0 < m)
    (hlo : ∀ x ∈ K, m ≤ f x) (hhi : ∀ x ∈ K, f x ≤ M) : Weight K :=
  BoundedWeight.ofReal f (hf.aestronglyMeasurable hK).aemeasurable hm
    ((ae_restrict_mem hK).mono (fun x hx => hlo x hx))
    ((ae_restrict_mem hK).mono (fun x hx => hhi x hx))

theorem continuousDensityWeight_density {d : ℕ} {K : Set (Space d)} (hK : MeasurableSet K)
    (f : Space d → ℝ) (hf : ContinuousOn f K) {m M : ℝ} (hm : 0 < m)
    (hlo : ∀ x ∈ K, m ≤ f x) (hhi : ∀ x ∈ K, f x ≤ M) :
    (fun x => ((continuousDensityWeight hK f hf hm hlo hhi).density x : ℝ)) =ᵐ[volume.restrict K] f :=
  BoundedWeight.ofReal_density _ _ _ _ _

end HotSpots.WeightedSobolev
