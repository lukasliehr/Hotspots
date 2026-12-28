import HotSpots.Core.SpectralGap.IntervalACWeakPair
import HotSpots.Core.SpectralGap.IntervalEndpointLimit

/-! A single AC representative on the positive half-open unit interval,
constructed from the actual local weak pair by one anchored primitive. -/
noncomputable section
set_option autoImplicit false
open MeasureTheory Set Filter
open scoped Topology ContDiff

namespace HotSpots.RealLine

theorem HasWeakDerivative.restrict {K J : Set ℝ} {f g : ℝ → ℝ}
    (h : HasWeakDerivative K f g) (hJK : J ⊆ K) : HasWeakDerivative J f g := by
  apply weakDerivative_iff_gradient.mpr
  exact (weakDerivative_iff_gradient.mp h).restrict (preimage_mono hJK)

theorem local_weak_primitive {f g : ℝ → ℝ}
    (h : ∀ a ∈ Ioo (0 : ℝ) 1, HasWeakDerivative (Ioo a 1) f g) :
    ∃ F : ℝ → ℝ, ∀ a ∈ Ioo (0 : ℝ) 1,
      AbsolutelyContinuousOnInterval F a 1 ∧
      F =ᵐ[volume.restrict (Ioo a 1)] f ∧
      (∀ᵐ t ∂volume.restrict (Ioo a 1), HasDerivAt F (g t) t) := by
  let P : ℝ → ℝ := fun x => ∫ t in (1 : ℝ)..x, g t
  have hPac (a : ℝ) (ha : a ∈ Ioo (0 : ℝ) 1) :
      AbsolutelyContinuousOnInterval P a 1 :=
    (memLp_intervalIntegrable ha.2.le (h a ha).2.1).absolutelyContinuousOnInterval_intervalIntegral
      (by simp [ha.2.le])
  have hPd (a : ℝ) (ha : a ∈ Ioo (0 : ℝ) 1) :
      ∀ᵐ t ∂volume.restrict (Ioo a 1), HasDerivAt P (g t) t := by
    have hg := memLp_intervalIntegrable ha.2.le (h a ha).2.1
    filter_upwards [ae_restrict_of_ae hg.ae_hasDerivAt_integral,
      ae_restrict_mem measurableSet_Ioo] with t ht htI
    exact ht (by simpa only [uIcc_of_le ha.2.le] using Ioo_subset_Icc_self htI) 1
      (by simp [uIcc_of_le ha.2.le, ha.2.le])
  have hz (a : ℝ) (ha : a ∈ Ioo (0 : ℝ) 1) :
      ∃ c : ℝ, (f - P) =ᵐ[volume.restrict (Ioo a 1)] (fun _ => c) := by
    have hP₂ := continuous_memLp_interval
      (by simpa only [uIcc_of_le ha.2.le] using (hPac a ha).continuousOn)
    have hw := weakDerivative_of_ac_interval ha.2.le (hPac a ha) hP₂
      (h a ha).2.1 ((hPd a ha).mono fun _ ht => ht.deriv)
    have hh : HasWeakDerivative (Ioo a 1) (f - P) (fun _ => 0) := by
      have hh := (h a ha).sub hw
      have heq : g - g = (fun _ : ℝ => 0) := by funext x; simp
      rw [heq] at hh
      exact hh
    exact hh.eq_const_of_zero isOpen_Ioo (convex_Ioo a 1).isPreconnected
  obtain ⟨c, hc⟩ := hz (1 / 2) (by constructor <;> norm_num)
  have hca (a : ℝ) (ha : a ∈ Ioo (0 : ℝ) 1) :
      (f - P) =ᵐ[volume.restrict (Ioo a 1)] (fun _ => c) := by
    obtain ⟨d, hd⟩ := hz a ha
    have hd' := ae_restrict_of_ae_restrict_of_subset
      (Ioo_subset_Ioo (le_max_left a (1 / 2)) le_rfl) hd
    have hc' := ae_restrict_of_ae_restrict_of_subset
      (Ioo_subset_Ioo (le_max_right a (1 / 2)) le_rfl) hc
    have hmax : max a (1 / 2 : ℝ) < 1 := max_lt ha.2 (by norm_num)
    have hμ : volume (Ioo (max a (1 / 2 : ℝ)) 1) ≠ 0 := by
      rw [Real.volume_Ioo]
      exact (ENNReal.ofReal_pos.mpr (sub_pos.mpr hmax)).ne'
    obtain ⟨x, _, hx⟩ := Measure.exists_mem_of_measure_ne_zero_of_ae hμ (hd'.and hc')
    have he : d = c := hx.1.symm.trans hx.2
    simpa only [he] using hd
  refine ⟨fun x => c + P x, ?_⟩
  intro a ha
  refine ⟨?_, ?_, ?_⟩
  · exact (contDiff_const : ContDiff ℝ 1 (fun _ : ℝ => c)).contDiffOn.absolutelyContinuousOnInterval.fun_add
      (hPac a ha)
  · filter_upwards [hca a ha] with x hx
    change f x - P x = c at hx
    linarith
  · exact (hPd a ha).mono fun x hx => hx.const_add c

theorem unit_interval_eq_union_slabs :
    Ioo (0 : ℝ) 1 = ⋃ n : ℕ, Ioo (endpointSequence 1 n) 1 := by
  ext s
  simp only [mem_Ioo, mem_iUnion]
  constructor
  · intro hs
    have ht := (endpointSequence_tendsto 1).eventually (gt_mem_nhds hs.1)
    obtain ⟨n, hn⟩ := ht.exists
    exact ⟨n, hn, hs.2⟩
  · rintro ⟨n, hn, hs⟩
    exact ⟨lt_trans (endpointSequence_pos (by norm_num : (0 : ℝ) < 1) n) hn, hs⟩

theorem ae_unit_of_ae_slabs {P : ℝ → Prop}
    (h : ∀ n : ℕ, ∀ᵐ s ∂volume.restrict (Ioo (endpointSequence 1 n) 1), P s) :
    ∀ᵐ s ∂volume.restrict (Ioo (0 : ℝ) 1), P s := by
  rw [unit_interval_eq_union_slabs]
  exact (ae_restrict_iUnion_iff _ _).mpr h

theorem local_weak_of_countable_slabs {f g : ℝ → ℝ}
    (h : ∀ n : ℕ, HasWeakDerivative (Ioo (endpointSequence 1 n) 1) f g) :
    ∀ a ∈ Ioo (0 : ℝ) 1, HasWeakDerivative (Ioo a 1) f g := by
  intro a ha
  obtain ⟨n, hn⟩ := ((endpointSequence_tendsto 1).eventually (gt_mem_nhds ha.1)).exists
  exact (h n).restrict (Ioo_subset_Ioo hn.le le_rfl)

end HotSpots.RealLine
