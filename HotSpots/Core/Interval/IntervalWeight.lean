import HotSpots.Core.Interval.IntervalMixedSpace

/-! Positive continuous interval weights supply the actual bounded density
used by the weighted graph and mixed trace space.
-/

noncomputable section
set_option autoImplicit false
open MeasureTheory Set Filter
open scoped NNReal Topology

namespace HotSpots.Interval

open RealLine

theorem continuous_weight_bounds {A : ℝ} (hA : 0 < A) {w : ℝ → ℝ}
    (hw : ContinuousOn w (Icc 0 A)) (hp : ∀ x ∈ Icc 0 A, 0 < w x) :
    ∃ m M : ℝ≥0, 0 < m ∧ ∀ x ∈ Icc 0 A, (m : ℝ) ≤ w x ∧ w x ≤ M := by
  obtain ⟨a, ha, hmin⟩ := isCompact_Icc.exists_isMinOn ⟨0, le_rfl, hA.le⟩ hw
  obtain ⟨b, hb, hmax⟩ := isCompact_Icc.exists_isMaxOn ⟨0, le_rfl, hA.le⟩ hw
  refine ⟨⟨w a, (hp a ha).le⟩, ⟨w b, (hp b hb).le⟩, hp a ha, ?_⟩
  intro x hx
  exact ⟨hmin hx, hmax hx⟩

def continuousWeight {A : ℝ} (hA : 0 < A) (w : ℝ → ℝ)
    (hw : ContinuousOn w (Icc 0 A)) (hp : ∀ x ∈ Icc 0 A, 0 < w x) :
    WeightedSobolev.Weight (domain A) where
  density := fun x => Real.toNNReal (w (coordinate x))
  measurable := by
    have hm : AEMeasurable w (volume.restrict (Ioo 0 A)) :=
      ((hw.mono Ioo_subset_Icc_self).aestronglyMeasurable measurableSet_Ioo).aemeasurable
    exact (measurable_real_toNNReal.comp_aemeasurable hm).comp_quasiMeasurePreserving
      (coordinate_restrict (Ioo 0 A)).quasiMeasurePreserving
  lower := (continuous_weight_bounds hA hw hp).choose
  upper := (continuous_weight_bounds hA hw hp).choose_spec.choose
  lower_pos := (continuous_weight_bounds hA hw hp).choose_spec.choose_spec.1
  lower_bound := by
    filter_upwards [ae_restrict_mem (domain_open A).measurableSet] with x hx
    have h := (continuous_weight_bounds hA hw hp).choose_spec.choose_spec.2
      (coordinate x) (Ioo_subset_Icc_self hx)
    exact (Real.le_toNNReal_iff_coe_le (hp (coordinate x) (Ioo_subset_Icc_self hx)).le).mpr h.1
  upper_bound := by
    filter_upwards [ae_restrict_mem (domain_open A).measurableSet] with x hx
    have h := (continuous_weight_bounds hA hw hp).choose_spec.choose_spec.2
      (coordinate x) (Ioo_subset_Icc_self hx)
    exact Real.toNNReal_le_iff_le_coe.mpr h.2

theorem continuousWeight_density {A : ℝ} (hA : 0 < A) (w : ℝ → ℝ)
    (hw : ContinuousOn w (Icc 0 A)) (hp : ∀ x ∈ Icc 0 A, 0 < w x) :
    (fun x => ((continuousWeight hA w hw hp).density x : ℝ))
      =ᵐ[volume.restrict (domain A)] (fun x => w (coordinate x)) := by
  filter_upwards [ae_restrict_mem (domain_open A).measurableSet] with x hx
  exact Real.coe_toNNReal _ (hp (coordinate x) (Ioo_subset_Icc_self hx)).le

theorem continuousWeight_integral {A : ℝ} (hA : 0 < A) (w : ℝ → ℝ)
    (hw : ContinuousOn w (Icc 0 A)) (hp : ∀ x ∈ Icc 0 A, 0 < w x) (f : ℝ → ℝ) :
    (∫ x, f (coordinate x) ∂(continuousWeight hA w hw hp).measure) =
      ∫ t in Ioo 0 A, w t * f t := by
  rw [BoundedWeight.integral_density]
  calc
    _ = ∫ x in domain A, w (coordinate x) * f (coordinate x) := by
      apply integral_congr_ae
      filter_upwards [continuousWeight_density hA w hw hp] with x hx
      rw [smul_eq_mul, hx]
    _ = _ := integral_coordinate (Ioo 0 A) (fun t => w t * f t)

end HotSpots.Interval
