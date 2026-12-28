import HotSpots.Definitions

/-! Translations act continuously and isometrically on the actual ambient L² space. -/

noncomputable section
set_option autoImplicit false
open MeasureTheory Set Metric Filter
open scoped Topology

namespace HotSpots.L2Translation

variable {d : ℕ} {E : Type*} [NormedAddCommGroup E]

def translationMap (h : Space d) : C(Space d, Space d) :=
  ⟨fun x => x - h, continuous_id.sub continuous_const⟩

theorem translationMap_continuous : Continuous (translationMap (d := d)) := by
  apply ContinuousMap.continuous_of_continuous_uncurry
  exact continuous_snd.sub continuous_fst

def translate (f : Lp E 2 (volume : Measure (Space d))) (h : Space d) :
    Lp E 2 (volume : Measure (Space d)) :=
  Lp.compMeasurePreserving (translationMap h) (measurePreserving_sub_right volume h) f

theorem translate_ae (f : Lp E 2 (volume : Measure (Space d))) (h : Space d) :
    translate f h =ᵐ[volume] (fun x => f (x - h)) :=
  Lp.coeFn_compMeasurePreserving f (measurePreserving_sub_right volume h)

theorem norm_translate (f : Lp E 2 (volume : Measure (Space d))) (h : Space d) :
    ‖translate f h‖ = ‖f‖ := Lp.norm_compMeasurePreserving f _

theorem translate_zero (f : Lp E 2 (volume : Measure (Space d))) : translate f 0 = f := by
  apply Lp.ext
  simpa only [sub_zero] using translate_ae f 0

theorem translate_continuous (f : Lp E 2 (volume : Measure (Space d))) :
    Continuous (translate f) :=
  continuous_const.compMeasurePreservingLp translationMap_continuous
    (fun h => measurePreserving_sub_right volume h) (by norm_num)

theorem translate_tendsto_zero (f : Lp E 2 (volume : Measure (Space d))) :
    Tendsto (translate f) (𝓝 0) (𝓝 f) := by
  simpa only [translate_zero] using (translate_continuous f).tendsto 0

/-- Uniform control on a closed ball of translation vectors, in the full L² norm. -/
theorem uniform_small_translations (f : Lp E 2 (volume : Measure (Space d)))
    {ε : ℝ} (hε : 0 < ε) :
    ∃ δ : ℝ, 0 < δ ∧ ∀ h : Space d, ‖h‖ ≤ δ → ‖translate f h - f‖ < ε := by
  have hc : ContinuousAt (translate f) 0 := (translate_continuous f).continuousAt
  obtain ⟨r, hr, hb⟩ := Metric.continuousAt_iff.mp hc ε hε
  refine ⟨r / 2, half_pos hr, ?_⟩
  intro h hh
  have hhr : dist h 0 < r := by rw [dist_zero_right]; linarith
  have hi := hb hhr
  simpa only [translate_zero, dist_eq_norm] using hi

theorem norm_translate_sub_le (f : Lp E 2 (volume : Measure (Space d))) (h : Space d) :
    ‖translate f h - f‖ ≤ 2 * ‖f‖ := by
  calc
    _ ≤ ‖translate f h‖ + ‖f‖ := norm_sub_le _ _
    _ = 2 * ‖f‖ := by rw [norm_translate]; ring

def localError (K : Set (Space d)) (f : Lp E 2 (volume : Measure (Space d)))
    (h : Space d) : ℝ :=
  ‖((Lp.memLp (translate f h - f)).restrict K).toLp (translate f h - f)‖

theorem localError_le (K : Set (Space d)) (f : Lp E 2 (volume : Measure (Space d)))
    (h : Space d) : localError K f h ≤ ‖translate f h - f‖ :=
  norm_Lp_toLp_restrict_le K (translate f h - f)

def localModulus (K : Set (Space d)) (f : Lp E 2 (volume : Measure (Space d)))
    (δ : ℝ) : ℝ := sSup (localError K f '' closedBall (0 : Space d) δ)

theorem localModulus_tendsto (K : Set (Space d)) (f : Lp E 2 (volume : Measure (Space d))) :
    Tendsto (localModulus K f) (𝓝[≥] (0 : ℝ)) (𝓝 0) := by
  apply Metric.tendsto_nhds.mpr
  intro ε hε
  obtain ⟨r, hr, hb⟩ := uniform_small_translations f (half_pos hε)
  filter_upwards [self_mem_nhdsWithin,
    (show ∀ᶠ δ in 𝓝[≥] (0 : ℝ), δ < r from
      eventually_nhdsWithin_of_eventually_nhds (gt_mem_nhds hr))] with δ hδ hδr
  have hn : (localError K f '' closedBall (0 : Space d) δ).Nonempty :=
    (nonempty_closedBall.mpr hδ).image _
  have hbounded : BddAbove (localError K f '' closedBall (0 : Space d) δ) := by
    refine ⟨2 * ‖f‖, ?_⟩
    rintro z ⟨h, _, rfl⟩
    exact (localError_le K f h).trans (norm_translate_sub_le f h)
  have hnonneg : 0 ≤ localModulus K f δ := by
    obtain ⟨z, hz⟩ := hn
    obtain ⟨h, hh, rfl⟩ := hz
    exact (norm_nonneg _).trans (le_csSup hbounded ⟨h, hh, rfl⟩)
  have hupper : localModulus K f δ ≤ ε / 2 := by
    apply csSup_le hn
    rintro z ⟨h, hh, rfl⟩
    have hhr : ‖h‖ ≤ r := (by simpa using hh : ‖h‖ ≤ δ).trans hδr.le
    exact (localError_le K f h).trans (hb h hhr).le
  rw [dist_zero_right, Real.norm_eq_abs, abs_of_nonneg hnonneg]
  linarith

end HotSpots.L2Translation
