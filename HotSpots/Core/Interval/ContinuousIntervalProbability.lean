import HotSpots.Core.SpectralGap.WeightRealIntegral
import HotSpots.Core.SpectralGap.NormalizedIntegrals
import HotSpots.Core.Interval.NormalizedDensityBound

/-! Actual normalized probabilities for continuous positive real interval
densities, including their exact integral and Lp formulas. -/

noncomputable section
set_option autoImplicit false
open MeasureTheory Set Filter
open scoped ENNReal

namespace HotSpots.ContinuousInterval

theorem bounds {a b : ℝ} (hab : a < b) {w : ℝ → ℝ}
    (hw : ContinuousOn w (Icc a b)) (hp : ∀ x ∈ Icc a b, 0 < w x) :
    ∃ m M : ℝ, 0 < m ∧ ∀ x ∈ Icc a b, m ≤ w x ∧ w x ≤ M := by
  obtain ⟨x, hx, hmin⟩ := isCompact_Icc.exists_isMinOn ⟨a, le_rfl, hab.le⟩ hw
  obtain ⟨y, hy, hmax⟩ := isCompact_Icc.exists_isMaxOn ⟨a, le_rfl, hab.le⟩ hw
  exact ⟨w x, w y, hp x hx, fun z hz => ⟨hmin hz, hmax hz⟩⟩

def weight {a b : ℝ} (hab : a < b) (w : ℝ → ℝ)
    (hw : ContinuousOn w (Icc a b)) (hp : ∀ x ∈ Icc a b, 0 < w x) :
    BoundedWeight (volume.restrict (Ioo a b)) :=
  BoundedWeight.ofReal w
    ((hw.mono Ioo_subset_Icc_self).aestronglyMeasurable measurableSet_Ioo).aemeasurable
    (bounds hab hw hp).choose_spec.choose_spec.1
    ((ae_restrict_mem measurableSet_Ioo).mono (fun x hx =>
      ((bounds hab hw hp).choose_spec.choose_spec.2 x (Ioo_subset_Icc_self hx)).1))
    ((ae_restrict_mem measurableSet_Ioo).mono (fun x hx =>
      ((bounds hab hw hp).choose_spec.choose_spec.2 x (Ioo_subset_Icc_self hx)).2))

theorem weight_density {a b : ℝ} (hab : a < b) (w : ℝ → ℝ)
    (hw : ContinuousOn w (Icc a b)) (hp : ∀ x ∈ Icc a b, 0 < w x) :
    (fun x => ((weight hab w hw hp).density x : ℝ)) =ᵐ[volume.restrict (Ioo a b)] w := by
  filter_upwards [ae_restrict_mem measurableSet_Ioo] with x hx
  exact Real.coe_toNNReal _ (hp x (Ioo_subset_Icc_self hx)).le

theorem weight_integral {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {a b : ℝ} (hab : a < b) (w : ℝ → ℝ)
    (hw : ContinuousOn w (Icc a b)) (hp : ∀ x ∈ Icc a b, 0 < w x) (F : ℝ → E) :
    (∫ x, F x ∂(weight hab w hw hp).measure) = ∫ x in Ioo a b, w x • F x :=
  (weight hab w hw hp).integral_real_density (weight_density hab w hw hp) F

theorem base_ne_zero {a b : ℝ} (hab : a < b) : volume.restrict (Ioo a b) ≠ 0 := by
  intro h
  have hm := congrArg (fun μ : Measure ℝ => μ univ) h
  have hp : 0 < volume (Ioo a b) := by simp [Real.volume_Ioo, hab]
  exact hp.ne' (by simpa using hm)

theorem mass_eq {a b : ℝ} (hab : a < b) (w : ℝ → ℝ)
    (hw : ContinuousOn w (Icc a b)) (hp : ∀ x ∈ Icc a b, 0 < w x) :
    (weight hab w hw hp).measure.real univ = ∫ x in Ioo a b, w x := by
  have hi := weight_integral hab w hw hp (fun _ => (1 : ℝ))
  simpa only [integral_const, smul_eq_mul, mul_one] using hi

theorem mass_pos {a b : ℝ} (hab : a < b) (w : ℝ → ℝ)
    (hw : ContinuousOn w (Icc a b)) (hp : ∀ x ∈ Icc a b, 0 < w x) :
    0 < ∫ x in Ioo a b, w x := by
  rw [← mass_eq hab w hw hp]
  exact (weight hab w hw hp).mass_real_pos (base_ne_zero hab)

def probabilityWeight {a b : ℝ} (hab : a < b) (w : ℝ → ℝ)
    (hw : ContinuousOn w (Icc a b)) (hp : ∀ x ∈ Icc a b, 0 < w x) :
    BoundedWeight (volume.restrict (Ioo a b)) :=
  (weight hab w hw hp).normalize (base_ne_zero hab)

def probability {a b : ℝ} (hab : a < b) (w : ℝ → ℝ)
    (hw : ContinuousOn w (Icc a b)) (hp : ∀ x ∈ Icc a b, 0 < w x) : Measure ℝ :=
  (probabilityWeight hab w hw hp).measure

instance probability_isProbability {a b : ℝ} (hab : a < b) (w : ℝ → ℝ)
    (hw : ContinuousOn w (Icc a b)) (hp : ∀ x ∈ Icc a b, 0 < w x) :
    IsProbabilityMeasure (probability hab w hw hp) := by
  unfold probability probabilityWeight
  infer_instance

theorem probability_integral {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {a b : ℝ} (hab : a < b) (w : ℝ → ℝ)
    (hw : ContinuousOn w (Icc a b)) (hp : ∀ x ∈ Icc a b, 0 < w x) (F : ℝ → E) :
    (∫ x, F x ∂probability hab w hw hp) =
      (∫ x in Ioo a b, w x)⁻¹ • ∫ x in Ioo a b, w x • F x := by
  rw [probability, probabilityWeight, BoundedWeight.integral_normalize, mass_eq, weight_integral]

theorem probability_memLp_iff {E : Type*} [NormedAddCommGroup E] {a b : ℝ}
    (hab : a < b) (w : ℝ → ℝ) (hw : ContinuousOn w (Icc a b))
    (hp : ∀ x ∈ Icc a b, 0 < w x) (F : ℝ → E) (p : ℝ≥0∞) :
    MemLp F p (probability hab w hw hp) ↔ MemLp F p (volume.restrict (Ioo a b)) :=
  (probabilityWeight hab w hw hp).memLp_iff

theorem probability_congr {a b : ℝ} (hab : a < b) {w v : ℝ → ℝ}
    (hw : ContinuousOn w (Icc a b)) (hv : ContinuousOn v (Icc a b))
    (hpw : ∀ x ∈ Icc a b, 0 < w x) (hpv : ∀ x ∈ Icc a b, 0 < v x)
    (he : EqOn w v (Icc a b)) : probability hab w hw hpw = probability hab v hv hpv := by
  have hm : (weight hab w hw hpw).measure = (weight hab v hv hpv).measure := by
    apply withDensity_congr_ae
    filter_upwards [ae_restrict_mem measurableSet_Ioo] with x hx
    change ENNReal.ofReal (w x) = ENNReal.ofReal (v x)
    rw [he (Ioo_subset_Icc_self hx)]
  rw [probability, probability, probabilityWeight, probabilityWeight,
    BoundedWeight.measure_normalize, BoundedWeight.measure_normalize, hm]

end HotSpots.ContinuousInterval
