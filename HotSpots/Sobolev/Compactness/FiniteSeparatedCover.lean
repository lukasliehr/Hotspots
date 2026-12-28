import HotSpots.Definitions
import Mathlib.Topology.MetricSpace.CoveringNumbers

/-! Finite separated centers covering a compact metric set at the prescribed scale. -/

noncomputable section
set_option autoImplicit false
open Set Metric
open scoped ENNReal NNReal

namespace HotSpots.ConvexDomain

theorem exists_finite_separated_cover {E : Type*} [MetricSpace E] {K : Set E}
    (hK : IsCompact K) (hn : K.Nonempty) {ε : ℝ} (hε : 0 < ε) :
    ∃ C : Finset E, (↑C : Set E) ⊆ K ∧ C.Nonempty ∧
      (↑C : Set E).Pairwise (fun x y => ε < dist x y) ∧
      ∀ x ∈ K, ∃ y ∈ C, dist x y ≤ ε := by
  classical
  let e : ℝ≥0 := ⟨ε, hε.le⟩
  have he : e ≠ 0 := by
    intro heq
    have heq' := congrArg (fun t : ℝ≥0 => (t : ℝ)) heq
    exact hε.ne' heq'
  obtain ⟨N, _, hN, hcN⟩ := exists_finite_isCover_of_isCompact
    (div_ne_zero he (by norm_num : (2 : ℝ≥0) ≠ 0)) hK
  have hp : packingNumber e K ≠ ⊤ := by
    apply ne_top_of_le_ne_top (Set.encard_ne_top_iff.mpr hN)
    calc
      packingNumber e K = packingNumber (2 * (e / 2)) K := by congr 1; ring
      _ ≤ externalCoveringNumber (e / 2) K := packingNumber_two_mul_le_externalCoveringNumber _ _
      _ ≤ N.encard := hcN.externalCoveringNumber_le_encard
  let S := maximalSeparatedSet e K
  have hS : S.Finite := Set.encard_ne_top_iff.mp (by
    dsimp [S]
    rw [encard_maximalSeparatedSet hp]
    exact hp)
  have hsub : S ⊆ K := maximalSeparatedSet_subset
  have hcS : IsCover e K S := isCover_maximalSeparatedSet hp
  refine ⟨hS.toFinset, by simpa only [hS.coe_toFinset] using hsub,
    by simpa using hcS.nonempty hn, ?_, ?_⟩
  · rw [hS.coe_toFinset]
    intro x hx y hy hxy
    have hd := isSeparated_maximalSeparatedSet hx hy hxy (ε := e)
    change (e : ℝ) < dist x y
    have hd' : e < nndist x y := by simpa only [edist_nndist, ENNReal.coe_lt_coe] using hd
    exact_mod_cast hd'
  · intro x hx
    obtain ⟨y, hy, hxy⟩ := hcS hx
    refine ⟨y, hS.mem_toFinset.mpr hy, ?_⟩
    change dist x y ≤ (e : ℝ)
    have hd' : nndist x y ≤ e := by
      change edist x y ≤ (e : ℝ≥0∞) at hxy
      simpa only [edist_nndist, ENNReal.coe_le_coe] using hxy
    exact_mod_cast hd'

end HotSpots.ConvexDomain
