import HotSpots.Sobolev.Calculus.WeakAbsoluteValue

/-! Positive, negative and shifted positive parts in the original weak graph,
with the exact indicator gradients and equivalent weighted statements. -/

noncomputable section
set_option autoImplicit false
open MeasureTheory Set Filter

namespace HotSpots.AbsoluteValue

theorem half_abs_add (s : ℝ) : (1 / 2 : ℝ) * (|s| + s) = max s 0 := by
  rcases le_total s 0 with hs | hs
  · rw [abs_of_nonpos hs, max_eq_right hs]; ring
  · rw [abs_of_nonneg hs, max_eq_left hs]; ring

theorem half_signum_add {E : Type*} [AddCommGroup E] [Module ℝ E]
    (s : ℝ) (v : E) (hz : s = 0 → v = 0) :
    (1 / 2 : ℝ) • (signum s • v + v) = if 0 < s then v else 0 := by
  rcases lt_trichotomy s 0 with hs | hs | hs
  · rw [signum_neg hs, neg_one_smul, neg_add_cancel, smul_zero, if_neg (not_lt_of_ge hs.le)]
  · rw [hz hs]
    simp
  · rw [signum_pos hs, one_smul, if_pos hs, ← two_smul ℝ v, smul_smul]
    norm_num

end HotSpots.AbsoluteValue

namespace HotSpots

variable {d : ℕ} {K : Set (Space d)}

theorem HasH1Gradient.positive_part (ho : IsOpen K) (hbounded : Bornology.IsBounded K)
    (hconvex : Convex ℝ K) (hne : K.Nonempty)
    {f : Space d → ℝ} {G : Space d → Space d} (hw : HasH1Gradient K f G) :
    HasH1Gradient K (fun x => max (f x) 0) (fun x => if 0 < f x then G x else 0) := by
  have h := ((hw.abs ho hbounded hconvex hne).add hw).smul (1 / 2 : ℝ)
  apply h.congr
  · filter_upwards [] with x
    exact AbsoluteValue.half_abs_add (f x)
  · filter_upwards [hw.zero_on_level ho hbounded hconvex hne 0] with x hx
    exact AbsoluteValue.half_signum_add (f x) (G x) hx

theorem HasH1Gradient.negative_part (ho : IsOpen K) (hbounded : Bornology.IsBounded K)
    (hconvex : Convex ℝ K) (hne : K.Nonempty)
    {f : Space d → ℝ} {G : Space d → Space d} (hw : HasH1Gradient K f G) :
    HasH1Gradient K (fun x => max (-f x) 0) (fun x => if f x < 0 then -G x else 0) := by
  simpa only [Pi.neg_apply, neg_pos] using hw.neg.positive_part ho hbounded hconvex hne

theorem HasH1Gradient.shifted_positive_part (ho : IsOpen K) (hbounded : Bornology.IsBounded K)
    (hconvex : Convex ℝ K) (hne : K.Nonempty)
    {f : Space d → ℝ} {G : Space d → Space d} (hw : HasH1Gradient K f G) (c : ℝ) :
    HasH1Gradient K (fun x => max (f x - c) 0) (fun x => if c < f x then G x else 0) := by
  let : IsFiniteMeasure (volume.restrict K) :=
    ⟨by simpa using hbounded.measure_lt_top (μ := volume)⟩
  simpa only [Pi.sub_apply, sub_zero, sub_pos] using
    (hw.sub (hasH1Gradient_const K c)).positive_part ho hbounded hconvex hne

namespace WeightedSobolev

theorem HasWeightedH1Gradient.positive_part (W : Weight K) (ho : IsOpen K)
    (hbounded : Bornology.IsBounded K) (hconvex : Convex ℝ K) (hne : K.Nonempty)
    {f : Space d → ℝ} {G : Space d → Space d} (hw : HasWeightedH1Gradient W f G) :
    HasWeightedH1Gradient W (fun x => max (f x) 0) (fun x => if 0 < f x then G x else 0) :=
  (hasWeightedH1Gradient_iff W).mpr
    (((hasWeightedH1Gradient_iff W).mp hw).positive_part ho hbounded hconvex hne)

theorem HasWeightedH1Gradient.negative_part (W : Weight K) (ho : IsOpen K)
    (hbounded : Bornology.IsBounded K) (hconvex : Convex ℝ K) (hne : K.Nonempty)
    {f : Space d → ℝ} {G : Space d → Space d} (hw : HasWeightedH1Gradient W f G) :
    HasWeightedH1Gradient W (fun x => max (-f x) 0) (fun x => if f x < 0 then -G x else 0) :=
  (hasWeightedH1Gradient_iff W).mpr
    (((hasWeightedH1Gradient_iff W).mp hw).negative_part ho hbounded hconvex hne)

theorem HasWeightedH1Gradient.shifted_positive_part (W : Weight K) (ho : IsOpen K)
    (hbounded : Bornology.IsBounded K) (hconvex : Convex ℝ K) (hne : K.Nonempty)
    {f : Space d → ℝ} {G : Space d → Space d} (hw : HasWeightedH1Gradient W f G) (c : ℝ) :
    HasWeightedH1Gradient W (fun x => max (f x - c) 0) (fun x => if c < f x then G x else 0) :=
  (hasWeightedH1Gradient_iff W).mpr
    (((hasWeightedH1Gradient_iff W).mp hw).shifted_positive_part ho hbounded hconvex hne c)

end WeightedSobolev
end HotSpots
