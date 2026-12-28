import HotSpots.Sobolev.Approximation.ConvexUniformCauchy

/-! Pointwise Cauchy limits from common interior balls and scalar zero-extension L² control. -/

noncomputable section
set_option autoImplicit false
open MeasureTheory Set Metric Filter
open scoped Topology NNReal

namespace HotSpots.InnerDomain

variable {d : ℕ} {D : Set (Space d)}

theorem pointwise_cauchy_of_local_ball {Z : ℕ → Space d → ℝ}
    (hi : ∀ n, MemLp (Z n) 2 (volume.restrict D))
    (hseq : CauchySeq (fun n => (hi n).toLp (Z n)))
    {x : Space d} {b : ℝ} (hb : 0 < b) (hball : closedBall x b ⊆ D)
    {L : ℝ≥0} (hLip : ∀ᶠ n in atTop, LipschitzOnWith L (Z n) (closedBall x b)) :
    CauchySeq (fun n => Z n x) := by
  apply Metric.cauchySeq_iff.mpr
  intro δ hδ
  let M : ℝ≥0 := L + L
  let ρ : ℝ := min (b + b) (δ / (2 * ((M : ℝ) + 1)))
  have hρ : 0 < ρ := lt_min (by positivity) (by positivity)
  let q : ℝ := (δ / 2) ^ 2 * (ConvexDomain.localVolumeConstant d b b * ρ ^ d)
  have hq : 0 < q := mul_pos (sq_pos_of_pos (by positivity))
    (mul_pos (ConvexDomain.localVolumeConstant_pos hb le_rfl) (pow_pos hρ _))
  obtain ⟨N, hN⟩ := Metric.cauchySeq_iff.mp hseq (Real.sqrt q) (Real.sqrt_pos.mpr hq)
  obtain ⟨J, hJ⟩ := eventually_atTop.mp hLip
  refine ⟨max N J, fun m hm n hn => ?_⟩
  have hmn := hN m (le_trans (le_max_left _ _) hm) n (le_trans (le_max_left _ _) hn)
  have hsquare : ‖(hi m).toLp (Z m) - (hi n).toLp (Z n)‖ ^ 2 < q := by
    rw [dist_eq_norm] at hmn
    nlinarith [Real.sq_sqrt hq.le, norm_nonneg ((hi m).toLp (Z m) - (hi n).toLp (Z n))]
  rw [Sobolev.norm_toLp_sub_sq] at hsquare
  have hBD : ball x b ⊆ D := ball_subset_closedBall.trans hball
  have hlocal : MemLp (fun y => Z m y - Z n y) 2 (volume.restrict (ball x b)) :=
    ((hi m).sub (hi n)).mono_measure (Measure.restrict_mono hBD le_rfl)
  have hsmall : (∫ y in ball x b, ‖Z m y - Z n y‖ ^ 2) < q := by
    apply lt_of_le_of_lt (setIntegral_mono_set ((hi m).sub (hi n)).norm.integrable_sq
      (Eventually.of_forall fun y => sq_nonneg _) (Eventually.of_forall fun y hy => hBD hy))
    exact hsquare
  have hL : LipschitzOnWith M (fun y => Z m y - Z n y) (closure (ball x b)) := by
    rw [closure_ball x hb.ne']
    exact (hJ m (le_trans (le_max_right _ _) hm)).sub
      (hJ n (le_trans (le_max_right _ _) hn))
  have hout : closure (ball x b) ⊆ closedBall x b := by rw [closure_ball x hb.ne']
  have hresult := ConvexDomain.norm_lt_of_l2_small isOpen_ball isBounded_ball (convex_ball x b)
    hb le_rfl (Subset.refl _) hout hL hlocal hδ hρ (min_le_left _ _) (min_le_right _ _)
    hsmall x (subset_closure (mem_ball_self hb))
  simpa only [dist_eq_norm] using hresult

theorem eventually_mem_of_compact_containment {Dj : ℕ → Set (Space d)}
    (hinner : ∀ S : Set (Space d), IsCompact S → S ⊆ D → ∀ᶠ j in atTop, S ⊆ Dj j)
    {x : Space d} (hx : x ∈ D) : ∀ᶠ j in atTop, x ∈ Dj j := by
  simpa only [singleton_subset_iff] using hinner {x} isCompact_singleton (singleton_subset_iff.mpr hx)

theorem inner_zero_pointwise_cauchy (ho : IsOpen D) {Dj : ℕ → Set (Space d)}
    (hinner : ∀ S : Set (Space d), IsCompact S → S ⊆ D → ∀ᶠ j in atTop, S ⊆ Dj j)
    {v : ℕ → Space d → ℝ} {L : ℝ≥0}
    (hv : ∀ j, LipschitzOnWith L (v j) (closure (Dj j)))
    (hi : ∀ j, MemLp ((Dj j).indicator (v j)) 2 (volume.restrict D))
    (hseq : CauchySeq (fun j => (hi j).toLp ((Dj j).indicator (v j))))
    {x : Space d} (hx : x ∈ D) :
    CauchySeq (fun j => (Dj j).indicator (v j) x) := by
  obtain ⟨r, hr, hball⟩ := Metric.isOpen_iff.mp ho x hx
  have hclosed : closedBall x (r / 2) ⊆ D :=
    (closedBall_subset_ball (half_lt_self hr)).trans hball
  apply pointwise_cauchy_of_local_ball hi hseq (half_pos hr) hclosed
  filter_upwards [hinner (closedBall x (r / 2)) (isCompact_closedBall _ _) hclosed] with j hj
  apply LipschitzOnWith.of_dist_le_mul
  intro y hy z hz
  rw [indicator_of_mem (hj hy), indicator_of_mem (hj hz)]
  exact (hv j).dist_le_mul y (subset_closure (hj hy)) z (subset_closure (hj hz))

end HotSpots.InnerDomain
