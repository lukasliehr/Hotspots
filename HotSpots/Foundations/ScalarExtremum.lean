import Mathlib.Analysis.Calculus.LocalExtr.Basic
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.Calculus.Deriv.Slope

/-! One-sided first derivative tests and the second derivative test, derived
from secant limits and the mean value theorem. -/

noncomputable section
set_option autoImplicit false
open Set Filter
open scoped Topology

namespace HotSpots.ScalarExtremum

theorem eventually_lt_right {f : ℝ → ℝ} {a v : ℝ}
    (hf : HasDerivWithinAt f v (Ioi a) a) (hv : v < 0) :
    ∀ᶠ t in 𝓝[>] a, f t < f a := by
  have ht := (hasDerivWithinAt_iff_tendsto_slope' self_notMem_Ioi).mp hf
  filter_upwards [ht.eventually (gt_mem_nhds hv), self_mem_nhdsWithin] with t ht ha
  rw [slope_def_field] at ht
  exact sub_neg.mp ((div_lt_iff₀ (sub_pos.mpr ha)).mp ht |>.trans_eq (zero_mul _))

theorem eventually_gt_right {f : ℝ → ℝ} {a v : ℝ}
    (hf : HasDerivWithinAt f v (Ioi a) a) (hv : 0 < v) :
    ∀ᶠ t in 𝓝[>] a, f a < f t := by
  have ht := (hasDerivWithinAt_iff_tendsto_slope' self_notMem_Ioi).mp hf
  filter_upwards [ht.eventually (lt_mem_nhds hv), self_mem_nhdsWithin] with t ht ha
  rw [slope_def_field] at ht
  exact sub_pos.mp ((div_pos_iff_of_pos_right (sub_pos.mpr ha)).mp ht)

theorem right_max_derivative_nonpos {f : ℝ → ℝ} {a v : ℝ}
    (hf : HasDerivWithinAt f v (Ioi a) a)
    (hm : ∀ᶠ t in 𝓝[>] a, f t ≤ f a) : v ≤ 0 := by
  apply le_of_tendsto ((hasDerivWithinAt_iff_tendsto_slope' self_notMem_Ioi).mp hf)
  filter_upwards [hm, self_mem_nhdsWithin] with t ht ha
  rw [slope_def_field]
  exact div_nonpos_of_nonpos_of_nonneg (sub_nonpos.mpr ht) (sub_nonneg.mpr ha.le)

theorem left_max_derivative_nonneg {f : ℝ → ℝ} {a v : ℝ}
    (hf : HasDerivWithinAt f v (Iio a) a)
    (hm : ∀ᶠ t in 𝓝[<] a, f t ≤ f a) : 0 ≤ v := by
  apply ge_of_tendsto ((hasDerivWithinAt_iff_tendsto_slope' self_notMem_Iio).mp hf)
  filter_upwards [hm, self_mem_nhdsWithin] with t ht ha
  rw [slope_def_field]
  exact div_nonneg_of_nonpos (sub_nonpos.mpr ht) (sub_nonpos.mpr ha.le)

theorem second_derivative_nonpos {f : ℝ → ℝ} {a v : ℝ}
    (hm : IsLocalMax f a) (hf : DifferentiableAt ℝ f a)
    (hff : HasDerivAt (deriv f) v a) : v ≤ 0 := by
  by_contra! hv
  have hz : deriv f a = 0 := hm.deriv_eq_zero
  have hp : ∀ᶠ t in 𝓝[>] a, 0 < deriv f t := by
    simpa only [hz] using eventually_gt_right hff.hasDerivWithinAt hv
  have hm' : ∀ᶠ t in 𝓝[>] a, f t ≤ f a := hm.filter_mono nhdsWithin_le_nhds
  obtain ⟨b, hab, hb⟩ := mem_nhdsGT_iff_exists_Ioc_subset.mp (hp.and hm')
  have hmono : StrictMonoOn f (Icc a b) := strictMonoOn_of_deriv_pos (convex_Icc a b)
    (fun t ht => by
      by_cases hta : t = a
      · subst t; exact hf.continuousAt.continuousWithinAt
      · exact (differentiableAt_of_deriv_ne_zero (hb ⟨lt_of_le_of_ne ht.1 (Ne.symm hta), ht.2⟩).1.ne').continuousAt.continuousWithinAt)
    (fun t ht => by
      rw [interior_Icc] at ht
      exact (hb (Ioo_subset_Ioc_self ht)).1)
  exact (not_lt_of_ge (hb ⟨hab, le_rfl⟩).2) (hmono ⟨le_rfl, hab.le⟩ ⟨hab.le, le_rfl⟩ hab)

end HotSpots.ScalarExtremum
