import Mathlib

/-! Uniqueness for a continuous linear system on a compact interval, with
one-sided endpoint derivatives. The coefficient bound is obtained by compactness.
-/

noncomputable section
set_option autoImplicit false
open Set Filter
open scoped Topology

namespace HotSpots.IntervalODE

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

theorem zero_of_zero_initial {a b : ℝ} {B : ℝ → E →L[ℝ] E} {f : ℝ → E}
    (hB : ContinuousOn B (Icc a b)) (hf : ContinuousOn f (Icc a b))
    (hd : ∀ t ∈ Icc a b, HasDerivWithinAt f (B t (f t)) (Icc a b) t) (h0 : f a = 0) :
    ∀ t ∈ Icc a b, f t = 0 := by
  obtain ⟨C, hC⟩ := isCompact_Icc.exists_bound_of_continuousOn hB
  refine eq_zero_of_abs_deriv_le_mul_abs_self_of_eq_zero_right
    (f' := fun t => B t (f t)) (K := C) hf ?_ h0 ?_
  · intro t ht
    exact (hd t (Ico_subset_Icc_self ht)).mono_of_mem_nhdsWithin
      (Filter.mem_of_superset (Icc_mem_nhdsGE ht.2) (Icc_subset_Icc ht.1 le_rfl))
  · intro t ht
    exact (B t).le_opNorm (f t) |>.trans
      (mul_le_mul_of_nonneg_right (hC t (Ico_subset_Icc_self ht)) (norm_nonneg _))

theorem eq_of_initial {a b : ℝ} {B : ℝ → E →L[ℝ] E} {f g : ℝ → E}
    (hB : ContinuousOn B (Icc a b)) (hf : ContinuousOn f (Icc a b))
    (hg : ContinuousOn g (Icc a b))
    (hdf : ∀ t ∈ Icc a b, HasDerivWithinAt f (B t (f t)) (Icc a b) t)
    (hdg : ∀ t ∈ Icc a b, HasDerivWithinAt g (B t (g t)) (Icc a b) t)
    (h0 : f a = g a) : EqOn f g (Icc a b) := by
  have hd : ∀ t ∈ Icc a b, HasDerivWithinAt (fun s => f s - g s)
      (B t (f t - g t)) (Icc a b) t := by
    intro t ht
    rw [map_sub]
    exact (hdf t ht).sub (hdg t ht)
  have hz := zero_of_zero_initial (f := fun t => f t - g t) hB (hf.sub hg) hd
    (by rw [h0, sub_self])
  intro t ht
  exact sub_eq_zero.mp (hz t ht)

end HotSpots.IntervalODE
