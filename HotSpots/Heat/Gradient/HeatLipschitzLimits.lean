import HotSpots.Heat.Approximation.InnerHeatStability
import HotSpots.Heat.Approximation.WeightHeatStability
import HotSpots.Heat.Approximation.InnerDomainLipschitzLimit

/-! Exact closure Lipschitz bounds pass through the two actual heat limits. -/
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 800000
open MeasureTheory Set Filter
open scoped Topology NNReal

namespace HotSpots.WeightedSobolev
variable {d : ℕ} {D : Set (Space d)}

/-- Existence of a bounded Lipschitz representative on the closed domain. -/
def ClosureLipschitz (W : Weight D) (L : ℝ≥0) (M : ℝ) (u : ScalarL2 W) : Prop :=
  ∃ F : Space d → ℝ, LipschitzOnWith L F (closure D) ∧
    (∀ x ∈ closure D, ‖F x‖ ≤ M) ∧ u =ᵐ[W.measure] F

theorem ClosureLipschitz.unique {W : Weight D} {L : ℝ≥0} {M : ℝ} {u : ScalarL2 W}
    (ho : IsOpen D) (h : ClosureLipschitz W L M u) :
    ∃ F : Space d → ℝ, LipschitzOnWith L F (closure D) ∧
      (∀ x ∈ closure D, ‖F x‖ ≤ M) ∧ u =ᵐ[W.measure] F ∧
      (∀ H : Space d → ℝ, ContinuousOn H (closure D) → u =ᵐ[W.measure] H → EqOn F H (closure D)) := by
  obtain ⟨F, hF, hb, he⟩ := h
  exact ⟨F, hF, hb, he, fun H hH hrep => Sobolev.lipschitz_representative_unique ho
    hF.continuousOn hH (W.ae_iff.mp he) (W.ae_iff.mp hrep)⟩

variable (W : Weight D) (hd : 0 < d) (ho : IsOpen D)
  (hb : Bornology.IsBounded D) (hc : Convex ℝ D) (hn : D.Nonempty)

theorem inner_heat_closure_lipschitz
    {A : ℕ → Set (Space d)} (hA : ∀ j, IsOpen (A j)) (hAD : ∀ j, A j ⊆ D)
    (hcA : ∀ j, Convex ℝ (A j)) (hnA : ∀ j, (A j).Nonempty)
    (hinner : ∀ S : Set (Space d), IsCompact S → S ⊆ D → ∀ᶠ j in atTop, S ⊆ A j)
    (t : ℝ≥0) (ht : 0 < t) (f : ScalarL2 W) {L : ℝ≥0} {M : ℝ} (hM : 0 ≤ M)
    (hrep : ∀ j, ClosureLipschitz (W.restrictDomain (hAD j)) L M
      (neumannHeat (W.restrictDomain (hAD j)) hd (hA j) (hb.subset (hAD j)) (hcA j) (hnA j) t
        (L2Restriction.restrict (W.measure_restrictDomain (hAD j) (hA j).measurableSet) f))) :
    ClosureLipschitz W L M (neumannHeat W hd ho hb hc hn t f) := by
  choose v hv hbound he using hrep
  let u (j : ℕ) := InnerDomain.extendedHeat W hd (hA j) (hAD j) (hb.subset (hAD j)) (hcA j) (hnA j) t f
  have hz (j : ℕ) : u j =ᵐ[W.measure] (A j).indicator (v j) := by
    apply (InnerDomain.extendedHeat_ae W hd (hA j) (hAD j) (hb.subset (hAD j)) (hcA j) (hnA j) t f).trans
    let w : Space d → ℝ := neumannHeat (W.restrictDomain (hAD j)) hd (hA j) (hb.subset (hAD j)) (hcA j) (hnA j) t
      (L2Restriction.restrict (W.measure_restrictDomain (hAD j) (hA j).measurableSet) f)
    have hh : w =ᵐ[(W.restrictDomain (hAD j)).measure] v j := he j
    rw [W.measure_restrictDomain (hAD j) (hA j).measurableSet, Filter.EventuallyEq, ae_restrict_iff' (hA j).measurableSet] at hh
    filter_upwards [hh] with x hx
    by_cases ha : x ∈ A j
    · simp only [indicator_of_mem ha]
      exact hx ha
    · simp only [indicator_of_notMem ha]
  have hi (j : ℕ) : MemLp ((A j).indicator (v j)) 2 W.measure :=
    (Lp.memLp (u j)).ae_eq (hz j)
  have heq (j : ℕ) : (hi j).toLp ((A j).indicator (v j)) = u j :=
    Lp.ext ((hi j).coeFn_toLp.trans (hz j).symm)
  let g := neumannHeat W hd ho hb hc hn t f
  have hlim := InnerDomain.actual_inner_heat_convergence W hd ho hb hc hn hA hAD hcA hnA hinner t ht f
  have hg : (Lp.memLp g).toLp g = g := Lp.ext (Lp.memLp g).coeFn_toLp
  have hseq : Tendsto (fun j => (hi j).toLp ((A j).indicator (v j))) atTop (𝓝 ((Lp.memLp g).toLp g)) := by
    simpa only [heq, hg] using hlim
  obtain ⟨F, hF, hbF, heF, _⟩ := InnerDomain.weighted_lipschitz_limit W ho hb hinner hM hv hbound hi (Lp.memLp g) hseq
  exact ⟨F, hF, hbF, heF⟩

theorem weight_heat_closure_lipschitz (V : ℕ → Weight D)
    {δ : ℕ → ℝ} (hlim : Tendsto δ atTop (𝓝 0))
    (hclose : ∀ j, ∀ᵐ x ∂volume.restrict D, |((V j).density x : ℝ) / (W.density x : ℝ) - 1| ≤ δ j)
    (t : ℝ≥0) (ht : 0 < t) (f : ScalarL2 W) {L : ℝ≥0} {M : ℝ} (hM : 0 ≤ M)
    (hrep : ∀ j, ClosureLipschitz (V j) L M
      (neumannHeat (V j) hd ho hb hc hn t (W.changeL2 (V j) f))) :
    ClosureLipschitz W L M (neumannHeat W hd ho hb hc hn t f) := by
  choose v hv hbound he using hrep
  let u (j : ℕ) := changedHeat W (V j) hd ho hb hc hn t f
  have hz (j : ℕ) : u j =ᵐ[W.measure] v j :=
    (changedHeat_ae W (V j) hd ho hb hc hn t f).trans (W.ae_iff.mpr ((V j).ae_iff.mp (he j)))
  have hi (j : ℕ) : MemLp (v j) 2 W.measure := (Lp.memLp (u j)).ae_eq (hz j)
  have heq (j : ℕ) : (hi j).toLp (v j) = u j := Lp.ext ((hi j).coeFn_toLp.trans (hz j).symm)
  let g := neumannHeat W hd ho hb hc hn t f
  have hop := tendsto_iff_norm_sub_tendsto_zero.mpr
    (actual_weight_heat_convergence W V hd ho hb hc hn hlim hclose t ht)
  have hseq : Tendsto (fun j => (hi j).toLp (v j)) atTop (𝓝 ((Lp.memLp g).toLp g)) := by
    have heval := ((ContinuousLinearMap.apply ℝ (ScalarL2 W) f).continuous.tendsto _).comp hop
    have hg : (Lp.memLp g).toLp g = g := Lp.ext (Lp.memLp g).coeFn_toLp
    simpa only [heq, hg, Function.comp_def, ContinuousLinearMap.apply_apply] using! heval
  obtain ⟨F, hF, hbF, heF, _⟩ := InnerDomain.fixed_lipschitz_limit_raw W ho hb hM hv hbound hi (Lp.memLp g) hseq
  exact ⟨F, hF, hbF, heF⟩

end HotSpots.WeightedSobolev
