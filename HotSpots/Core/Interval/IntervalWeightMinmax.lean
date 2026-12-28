import HotSpots.Core.Interval.IntervalWeightChange

/-! Relative continuous-weight bounds imply the actual Neumann and mixed
min–max inequalities. Positive rescaling and probability normalization preserve
every ordered value; the positive Neumann gap therefore needs no fixed mean. -/

noncomputable section
set_option autoImplicit false
open MeasureTheory Set Filter
open scoped NNReal

namespace HotSpots.Interval

open RealLine WeightedSobolev

def neumannValue {A : ℝ} (hA : 0 < A) (w : Weight (domain A)) (n : ℕ) : ℝ :=
  Variational.formValue (scalarMap w) (neumannSpectrum hA w) n

theorem continuousWeight_relative_bounds {A : ℝ} (hA : 0 < A) (w v : ℝ → ℝ)
    (hw : ContinuousOn w (Icc 0 A)) (hv : ContinuousOn v (Icc 0 A))
    (hp : ∀ t ∈ Icc 0 A, 0 < w t) (hq : ∀ t ∈ Icc 0 A, 0 < v t)
    {m M : ℝ} (hlo : ∀ t ∈ Icc 0 A, m * w t ≤ v t)
    (hhi : ∀ t ∈ Icc 0 A, v t ≤ M * w t) :
    ∀ᵐ x ∂volume.restrict (domain A),
      m * ((continuousWeight hA w hw hp).density x : ℝ) ≤
        ((continuousWeight hA v hv hq).density x : ℝ) ∧
      ((continuousWeight hA v hv hq).density x : ℝ) ≤
        M * ((continuousWeight hA w hw hp).density x : ℝ) := by
  filter_upwards [continuousWeight_density hA w hw hp, continuousWeight_density hA v hv hq,
    ae_restrict_mem (domain_open A).measurableSet] with x hx hy hxI
  rw [hx, hy]
  exact ⟨hlo (coordinate x) (Ioo_subset_Icc_self hxI),
    hhi (coordinate x) (Ioo_subset_Icc_self hxI)⟩

theorem continuous_mixed_weight_compare {A : ℝ} (hA : 0 < A) (w v : ℝ → ℝ)
    (hw : ContinuousOn w (Icc 0 A)) (hv : ContinuousOn v (Icc 0 A))
    (hp : ∀ t ∈ Icc 0 A, 0 < w t) (hq : ∀ t ∈ Icc 0 A, 0 < v t)
    {m M : ℝ} (hm : 0 < m) (hM : 0 < M)
    (hlo : ∀ t ∈ Icc 0 A, m * w t ≤ v t)
    (hhi : ∀ t ∈ Icc 0 A, v t ≤ M * w t) (n : ℕ) :
    (m / M) * mixedValue hA (continuousWeight hA w hw hp) n ≤
        mixedValue hA (continuousWeight hA v hv hq) n ∧
      mixedValue hA (continuousWeight hA v hv hq) n ≤
        (M / m) * mixedValue hA (continuousWeight hA w hw hp) n := by
  have hb := continuousWeight_relative_bounds hA w v hw hv hp hq hlo hhi
  exact mixed_weight_compare hA _ _ hm hM (hb.mono fun _ h => h.1) (hb.mono fun _ h => h.2) n

theorem continuous_neumann_weight_compare {A : ℝ} (hA : 0 < A) (w v : ℝ → ℝ)
    (hw : ContinuousOn w (Icc 0 A)) (hv : ContinuousOn v (Icc 0 A))
    (hp : ∀ t ∈ Icc 0 A, 0 < w t) (hq : ∀ t ∈ Icc 0 A, 0 < v t)
    {m M : ℝ} (hm : 0 < m) (hM : 0 < M)
    (hlo : ∀ t ∈ Icc 0 A, m * w t ≤ v t)
    (hhi : ∀ t ∈ Icc 0 A, v t ≤ M * w t) (n : ℕ) :
    (m / M) * neumannValue hA (continuousWeight hA w hw hp) n ≤
        neumannValue hA (continuousWeight hA v hv hq) n ∧
      neumannValue hA (continuousWeight hA v hv hq) n ≤
        (M / m) * neumannValue hA (continuousWeight hA w hw hp) n := by
  have hb := continuousWeight_relative_bounds hA w v hw hv hp hq hlo hhi
  exact neumann_weight_compare hA _ _ hm hM (hb.mono fun _ h => h.1) (hb.mono fun _ h => h.2) n

theorem mixedValue_scale {A : ℝ} (hA : 0 < A) (w : Weight (domain A))
    (c : ℝ≥0) (hc : 0 < c) (n : ℕ) : mixedValue hA (w.scale c hc) n = mixedValue hA w n := by
  have hcR : 0 < (c : ℝ) := by exact_mod_cast hc
  have hd : ∀ᵐ x ∂volume.restrict (domain A),
      ((w.scale c hc).density x : ℝ) = (c : ℝ) * (w.density x : ℝ) :=
    Eventually.of_forall fun x => NNReal.coe_mul c (w.density x)
  have hb := mixed_weight_compare hA w (w.scale c hc) hcR hcR
    (hd.mono fun _ h => h.ge) (hd.mono fun _ h => h.le) n
  rw [div_self hcR.ne', one_mul] at hb
  exact le_antisymm hb.2 hb.1

theorem neumannValue_scale {A : ℝ} (hA : 0 < A) (w : Weight (domain A))
    (c : ℝ≥0) (hc : 0 < c) (n : ℕ) : neumannValue hA (w.scale c hc) n = neumannValue hA w n := by
  have hcR : 0 < (c : ℝ) := by exact_mod_cast hc
  have hd : ∀ᵐ x ∂volume.restrict (domain A),
      ((w.scale c hc).density x : ℝ) = (c : ℝ) * (w.density x : ℝ) :=
    Eventually.of_forall fun x => NNReal.coe_mul c (w.density x)
  have hb := neumann_weight_compare hA w (w.scale c hc) hcR hcR
    (hd.mono fun _ h => h.ge) (hd.mono fun _ h => h.le) n
  rw [div_self hcR.ne', one_mul] at hb
  exact le_antisymm hb.2 hb.1

theorem mixedValue_normalize {A : ℝ} (hA : 0 < A) (w : Weight (domain A))
    (hμ : volume.restrict (domain A) ≠ 0) (n : ℕ) :
    mixedValue hA (w.normalize hμ) n = mixedValue hA w n :=
  mixedValue_scale hA w _ _ n

theorem neumannValue_normalize {A : ℝ} (hA : 0 < A) (w : Weight (domain A))
    (hμ : volume.restrict (domain A) ≠ 0) (n : ℕ) :
    neumannValue hA (w.normalize hμ) n = neumannValue hA w n :=
  neumannValue_scale hA w _ _ n

end HotSpots.Interval
