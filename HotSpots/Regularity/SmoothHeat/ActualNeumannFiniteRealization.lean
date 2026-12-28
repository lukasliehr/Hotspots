import HotSpots.Regularity.SmoothHeat.RegularSublevelClassicalHeat
import HotSpots.Heat.Gradient.SmoothHeatReduction

/-! The constructed finite classical extensions for the actual full
Neumann heat operator, including the pointwise closure bound. -/
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 800000
open MeasureTheory Set Filter Laplacian
open scoped Topology ContDiff NNReal

namespace HotSpots.WeightedSobolev
open ClassicalPDE
variable {n : ℕ} {q U : Space (n + 1) → ℝ} {c : ℝ}

theorem actual_neumann_finite_realization
    (hq : ContDiff ℝ ∞ q) (hqc : ConvexOn ℝ univ q)
    (hb : Bornology.IsBounded {y | q y < c}) (hn : ({y | q y < c} : Set _).Nonempty)
    (hr : ∀ x, q x = c → gradient q x ≠ 0) (hU : ContDiff ℝ ∞ U)
    (W : Weight {y | q y < c})
    (hdensity : (fun x => (W.density x : ℝ)) =ᵐ[volume.restrict {y | q y < c}]
      (fun x => Real.exp (-U x))) (f : ScalarL2 W) :
    FiniteHeatRealization W (by omega) (isOpen_lt hq.continuous continuous_const) hb
      (by simpa only [mem_univ, true_and] using hqc.convex_lt c) hn q c U f := by
  have ho : IsOpen {y | q y < c} := isOpen_lt hq.continuous continuous_const
  have hc : Convex ℝ {y | q y < c} := by
    simpa only [mem_univ, true_and] using hqc.convex_lt c
  let s := convexSpectrum W (by omega) ho hb hc hn
  obtain ⟨F, hF, hheat, hnormal, hrep⟩ :=
    spectral_finite_classical_realization hq hb hr hU W hdensity s 4 f
  intro a b ha hab
  refine ⟨Ioi 0, F, isOpen_Ioi, Subset.rfl, fun t ht => lt_of_lt_of_le ha ht.1,
    ?_, hheat, hnormal, hrep⟩
  intro t ht x hx
  exact (hF (t, x) ht).contDiffAt
    ((isOpen_lt continuous_const continuous_fst).mem_nhds ht)

theorem actual_neumann_compatible_realization
    (hq : ContDiff ℝ ∞ q) (hqc : ConvexOn ℝ univ q)
    (hb : Bornology.IsBounded {y | q y < c}) (hn : ({y | q y < c} : Set _).Nonempty)
    (hr : ∀ x, q x = c → gradient q x ≠ 0)
    {O : Set (Space (n + 1))} (hO : IsOpen O) (hDO : closure {y | q y < c} ⊆ O)
    (hU : ContDiffOn ℝ ∞ U O) (W : Weight {y | q y < c})
    (hdensity : (fun x => (W.density x : ℝ)) =ᵐ[volume.restrict {y | q y < c}]
      (fun x => Real.exp (-U x))) (f : ScalarL2 W) :
    ∃ F : ℝ × Space (n + 1) → ℝ,
      ContDiffOn ℝ ∞ F (Ioi 0 ×ˢ closure {y | q y < c}) ∧
      (∀ t : ℝ, 0 < t → ∀ x, q x < c →
        directional timeDirection F (t, x) = (Δ (spatialSlice F t)) x -
          inner ℝ (gradient U x) (gradient (spatialSlice F t) x)) ∧
      (∀ t : ℝ, 0 < t → ∀ x, q x = c →
        inner ℝ (gradient (spatialSlice F t) x)
          (NormalCoordinates.unitNormal (gradient q x)) = 0) ∧
      (∀ t : ℝ≥0, 0 < t →
        neumannHeat W (by omega) (isOpen_lt hq.continuous continuous_const) hb
          (by simpa only [mem_univ, true_and] using hqc.convex_lt c) hn t f =ᵐ[W.measure]
            spatialSlice F t) ∧
      (∀ K : ℕ, ∃ G : ℝ × Space (n + 1) → ℝ,
        ContDiffOn ℝ K G {p | 0 < p.1} ∧
          EqOn G F (Ioi 0 ×ˢ closure {y | q y < c})) ∧
      (∀ M : ℝ, (∀ᵐ x ∂W.measure, ‖f x‖ ≤ M) →
        ∀ t : ℝ, 0 < t → ∀ x ∈ closure {y | q y < c}, ‖F (t, x)‖ ≤ M) := by
  have ho : IsOpen {y | q y < c} := isOpen_lt hq.continuous continuous_const
  have hc : Convex ℝ {y | q y < c} := by
    simpa only [mem_univ, true_and] using hqc.convex_lt c
  let s := convexSpectrum W (by omega) ho hb hc hn
  obtain ⟨F, hF, hheat, hnormal, hrep, hext, hbound⟩ :=
    spectral_compatible_classical_heat hq hb hr hO hDO hU W hdensity s f
  exact ⟨F, hF, hheat, hnormal, hrep, hext, hbound⟩

theorem smoothHeatPremise (d : ℕ) (hd : 0 < d) : SmoothHeatPremise hd := by
  obtain ⟨n, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (Nat.ne_of_gt hd)
  intro q c hq hqc hb hn hr U hU hUc L hL W hdensity f hf
  exact actual_neumann_finite_realization hq hqc hb hn hr hU W hdensity f

end HotSpots.WeightedSobolev
