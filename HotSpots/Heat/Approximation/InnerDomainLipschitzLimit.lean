import HotSpots.Heat.Approximation.InnerDomainPointwiseLimit
import HotSpots.Sobolev.Approximation.BoundedGradientRepresentative
import HotSpots.Sobolev.Calculus.L2DominatedLimit

/-! Bounded inner-domain Lipschitz limits have the same exact closure bound.
Only scalar zero extensions occur in this argument. -/

noncomputable section
set_option autoImplicit false
open MeasureTheory Set Metric Filter
open scoped Topology NNReal

namespace HotSpots.InnerDomain

variable {d : ℕ} {D : Set (Space d)}

theorem lipschitz_limit (ho : IsOpen D) (hb : Bornology.IsBounded D)
    {Dj : ℕ → Set (Space d)}
    (hinner : ∀ S : Set (Space d), IsCompact S → S ⊆ D → ∀ᶠ j in atTop, S ⊆ Dj j)
    {v : ℕ → Space d → ℝ} {L : ℝ≥0} {M : ℝ} (hM : 0 ≤ M)
    (hv : ∀ j, LipschitzOnWith L (v j) (closure (Dj j)))
    (hbound : ∀ j, ∀ x ∈ closure (Dj j), ‖v j x‖ ≤ M)
    (hi : ∀ j, MemLp ((Dj j).indicator (v j)) 2 (volume.restrict D))
    {f : Space d → ℝ} (hf : MemLp f 2 (volume.restrict D))
    (hseq : Tendsto (fun j => (hi j).toLp ((Dj j).indicator (v j))) atTop (𝓝 (hf.toLp f))) :
    ∃ F : Space d → ℝ, LipschitzOnWith L F (closure D) ∧
      (∀ x ∈ closure D, ‖F x‖ ≤ M) ∧ f =ᵐ[volume.restrict D] F ∧
      (∀ H : Space d → ℝ, ContinuousOn H (closure D) → f =ᵐ[volume.restrict D] H →
        EqOn F H (closure D)) := by
  let : IsFiniteMeasure (volume.restrict D) := ⟨by simpa using hb.measure_lt_top (μ := volume)⟩
  let Z : ℕ → Space d → ℝ := fun j => (Dj j).indicator (v j)
  let w : Space d → ℝ := fun x => limUnder atTop (fun j => Z j x)
  have hlim (x : Space d) (hx : x ∈ D) : Tendsto (fun j => Z j x) atTop (𝓝 (w x)) :=
    (inner_zero_pointwise_cauchy ho hinner hv hi hseq.cauchySeq hx).tendsto_limUnder
  have hZw (j : ℕ) (x : Space d) : ‖Z j x‖ ≤ M := by
    by_cases hx : x ∈ Dj j
    · simpa only [Z, indicator_of_mem hx] using hbound j x (subset_closure hx)
    · simpa only [Z, indicator_of_notMem hx, norm_zero] using hM
  have hwLip : LipschitzOnWith L w D := by
    apply LipschitzOnWith.of_dist_le_mul
    intro x hx y hy
    apply le_of_tendsto ((hlim x hx).dist (hlim y hy))
    filter_upwards [eventually_mem_of_compact_containment hinner hx,
      eventually_mem_of_compact_containment hinner hy] with j hjx hjy
    simpa only [Z, indicator_of_mem hjx, indicator_of_mem hjy] using
      (hv j).dist_le_mul x (subset_closure hjx) y (subset_closure hjy)
  have hwb (x : Space d) (hx : x ∈ D) : ‖w x‖ ≤ M :=
    le_of_tendsto (hlim x hx).norm (Eventually.of_forall fun j => hZw j x)
  have hdom := L2Composition.dominated_limit (fun j => (hi j).aestronglyMeasurable)
    (memLp_const M : MemLp (fun _ : Space d => M) 2 (volume.restrict D))
    (fun j => Eventually.of_forall fun x => (hZw j x).trans (le_abs_self M))
    ((ae_restrict_mem ho.measurableSet).mono fun x hx => hlim x hx)
  have hnew := Sobolev.toLp_tendsto_of_integral_error hi hdom.1 hdom.2
  have he : hf.toLp f = hdom.1.toLp w := tendsto_nhds_unique hseq hnew
  have hfw : f =ᵐ[volume.restrict D] w := by
    apply hf.coeFn_toLp.symm.trans
    rw [he]
    exact hdom.1.coeFn_toLp
  obtain ⟨F, hF, hEq⟩ := hwLip.extend_real
  have hwF : w =ᵐ[volume.restrict D] F :=
    (ae_restrict_mem ho.measurableSet).mono fun x hx => hEq hx
  have hrep := hfw.trans hwF
  have hFb : ∀ x ∈ closure D, ‖F x‖ ≤ M := by
    apply DomainBasics.closure_norm_le_of_ae ho hF.continuous.continuousOn
    filter_upwards [hwF, ae_restrict_mem ho.measurableSet] with x hx hxD
    rw [← hx]
    exact hwb x hxD
  exact ⟨F, hF.lipschitzOnWith, hFb, hrep, fun H hH hrepH =>
    Sobolev.lipschitz_representative_unique ho hF.continuous.continuousOn hH hrep hrepH⟩

theorem weighted_lipschitz_limit (W : WeightedSobolev.Weight D)
    (ho : IsOpen D) (hb : Bornology.IsBounded D)
    {Dj : ℕ → Set (Space d)}
    (hinner : ∀ S : Set (Space d), IsCompact S → S ⊆ D → ∀ᶠ j in atTop, S ⊆ Dj j)
    {v : ℕ → Space d → ℝ} {L : ℝ≥0} {M : ℝ} (hM : 0 ≤ M)
    (hv : ∀ j, LipschitzOnWith L (v j) (closure (Dj j)))
    (hbound : ∀ j, ∀ x ∈ closure (Dj j), ‖v j x‖ ≤ M)
    (hi : ∀ j, MemLp ((Dj j).indicator (v j)) 2 W.measure)
    {f : Space d → ℝ} (hf : MemLp f 2 W.measure)
    (hseq : Tendsto (fun j => (hi j).toLp ((Dj j).indicator (v j))) atTop (𝓝 (hf.toLp f))) :
    ∃ F : Space d → ℝ, LipschitzOnWith L F (closure D) ∧
      (∀ x ∈ closure D, ‖F x‖ ≤ M) ∧ f =ᵐ[W.measure] F ∧
      (∀ H : Space d → ℝ, ContinuousOn H (closure D) → f =ᵐ[W.measure] H →
        EqOn F H (closure D)) := by
  have transfer {g : Space d → ℝ} (hg : MemLp g 2 W.measure) :
      W.toBase ℝ (hg.toLp g) = (W.memLp_iff.mp hg).toLp g := by
    apply Lp.ext
    exact ((W.toBase_ae ℝ _).trans (W.base_absolutelyContinuous.ae_eq hg.coeFn_toLp)).trans
      (W.memLp_iff.mp hg).coeFn_toLp.symm
  have ht := ((W.toBase ℝ).continuous.tendsto (hf.toLp f)).comp hseq
  simp only [Function.comp_def, transfer] at ht
  obtain ⟨F, hF, hFb, hrep, huniq⟩ := lipschitz_limit ho hb hinner hM hv hbound
    (fun j => W.memLp_iff.mp (hi j)) (W.memLp_iff.mp hf) ht
  exact ⟨F, hF, hFb, W.ae_iff.mpr hrep, fun H hH hrepH => huniq H hH (W.ae_iff.mp hrepH)⟩

theorem fixed_lipschitz_limit (W : WeightedSobolev.Weight D)
    (ho : IsOpen D) (hb : Bornology.IsBounded D)
    {v : ℕ → Space d → ℝ} {L : ℝ≥0} {M : ℝ} (hM : 0 ≤ M)
    (hv : ∀ j, LipschitzOnWith L (v j) (closure D))
    (hbound : ∀ j, ∀ x ∈ closure D, ‖v j x‖ ≤ M)
    (hi : ∀ j, MemLp (D.indicator (v j)) 2 W.measure)
    {f : Space d → ℝ} (hf : MemLp f 2 W.measure)
    (hseq : Tendsto (fun j => (hi j).toLp (D.indicator (v j))) atTop (𝓝 (hf.toLp f))) :
    ∃ F : Space d → ℝ, LipschitzOnWith L F (closure D) ∧
      (∀ x ∈ closure D, ‖F x‖ ≤ M) ∧ f =ᵐ[W.measure] F ∧
      (∀ H : Space d → ℝ, ContinuousOn H (closure D) → f =ᵐ[W.measure] H →
        EqOn F H (closure D)) :=
  weighted_lipschitz_limit W ho hb
    (fun S _ hS => Eventually.of_forall fun _ => hS) hM hv hbound hi hf hseq

theorem fixed_lipschitz_limit_raw (W : WeightedSobolev.Weight D)
    (ho : IsOpen D) (hb : Bornology.IsBounded D)
    {v : ℕ → Space d → ℝ} {L : ℝ≥0} {M : ℝ} (hM : 0 ≤ M)
    (hv : ∀ j, LipschitzOnWith L (v j) (closure D))
    (hbound : ∀ j, ∀ x ∈ closure D, ‖v j x‖ ≤ M)
    (hi : ∀ j, MemLp (v j) 2 W.measure)
    {f : Space d → ℝ} (hf : MemLp f 2 W.measure)
    (hseq : Tendsto (fun j => (hi j).toLp (v j)) atTop (𝓝 (hf.toLp f))) :
    ∃ F : Space d → ℝ, LipschitzOnWith L F (closure D) ∧
      (∀ x ∈ closure D, ‖F x‖ ≤ M) ∧ f =ᵐ[W.measure] F ∧
      (∀ H : Space d → ℝ, ContinuousOn H (closure D) → f =ᵐ[W.measure] H →
        EqOn F H (closure D)) := by
  have he (j : ℕ) : D.indicator (v j) =ᵐ[W.measure] v j := by
    apply W.ae_iff.mpr
    filter_upwards [ae_restrict_mem ho.measurableSet] with x hx
    exact indicator_of_mem hx _
  have hz (j : ℕ) : MemLp (D.indicator (v j)) 2 W.measure := (memLp_congr_ae (he j)).mpr (hi j)
  apply fixed_lipschitz_limit W ho hb hM hv hbound hz hf
  apply hseq.congr'
  apply Eventually.of_forall
  intro j
  apply Lp.ext
  exact (hi j).coeFn_toLp.trans ((he j).symm.trans (hz j).coeFn_toLp.symm)

end HotSpots.InnerDomain
