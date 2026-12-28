import HotSpots.Barrel.Geometry.BarrelGeometryBasic
import HotSpots.Sobolev.Approximation.ConvexSmoothDensity

/-! The entire barrel closure and frontier, including both boundary pieces and their intersection. -/

noncomputable section
set_option autoImplicit false
open Set Metric Filter
open scoped Topology

namespace HotSpots.Barrel

variable {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F] {D : Set E} {R : E → ℝ}

omit [NormedSpace ℝ E] in
theorem closedBarrel_subset_closure (hR : ContinuousOn R (closure D))
    (hpos : ∀ x ∈ closure D, 0 < R x) :
    closedBarrel (F := F) D R ⊆ closure (openBarrel D R) := by
  intro z hz
  obtain ⟨x, hx, ht⟩ := mem_closure_iff_seq_limit.mp hz.1
  have hRx := hpos z.1 hz.1
  have hRt : Tendsto (fun j => R (x j)) atTop (𝓝 (R z.1)) :=
    (hR z.1 hz.1).tendsto.comp (tendsto_nhdsWithin_iff.mpr
      ⟨ht, Eventually.of_forall fun j => subset_closure (hx j)⟩)
  let a : ℕ → ℝ := fun j => ConvexDomain.contractionParameter j * R (x j) / R z.1
  have ha : Tendsto a atTop (𝓝 1) := by
    simpa only [one_mul, div_self hRx.ne'] using
      (ConvexDomain.contractionParameter_tendsto.mul hRt).div_const (R z.1)
  have hw : Tendsto (fun j => a j • z.2) atTop (𝓝 z.2) := by
    simpa only [one_smul] using ha.smul (tendsto_const_nhds (x := z.2))
  apply mem_closure_of_tendsto (ht.prodMk_nhds hw)
  apply Eventually.of_forall
  intro j
  have hq := ConvexDomain.contractionParameter_bounds j
  have hrj := hpos (x j) (subset_closure (hx j))
  have haj : 0 ≤ a j := div_nonneg (mul_nonneg hq.1.le hrj.le) hRx.le
  refine ⟨hx j, ?_⟩
  change ‖a j • z.2‖ < R (x j)
  rw [norm_smul, Real.norm_of_nonneg haj]
  calc
    _ ≤ a j * R z.1 := mul_le_mul_of_nonneg_left hz.2 haj
    _ = ConvexDomain.contractionParameter j * R (x j) := div_mul_cancel₀ _ hRx.ne'
    _ < 1 * R (x j) := mul_lt_mul_of_pos_right hq.2 hrj
    _ = _ := one_mul _

omit [NormedSpace ℝ E] in
theorem openBarrel_closure (hR : ContinuousOn R (closure D))
    (hpos : ∀ x ∈ closure D, 0 < R x) :
    closure (openBarrel (F := F) D R) = closedBarrel D R :=
  le_antisymm (closure_minimal openBarrel_subset_closedBarrel (closedBarrel_isClosed hR))
    (closedBarrel_subset_closure hR hpos)

omit [NormedSpace ℝ E] in
theorem openBarrel_frontier (ho : IsOpen D) (hR : ContinuousOn R (closure D))
    (hpos : ∀ x ∈ closure D, 0 < R x) :
    frontier (openBarrel (F := F) D R) =
      {z | z.1 ∈ closure D ∧ ‖z.2‖ = R z.1} ∪
      {z | z.1 ∈ frontier D ∧ ‖z.2‖ ≤ R z.1} := by
  rw [frontier, (openBarrel_isOpen ho hR).interior_eq, openBarrel_closure hR hpos]
  rw [frontier, ho.interior_eq]
  ext z
  change (z.1 ∈ closure D ∧ ‖z.2‖ ≤ R z.1) ∧ ¬(z.1 ∈ D ∧ ‖z.2‖ < R z.1) ↔
    (z.1 ∈ closure D ∧ ‖z.2‖ = R z.1) ∨ ((z.1 ∈ closure D ∧ z.1 ∉ D) ∧ ‖z.2‖ ≤ R z.1)
  constructor
  · rintro ⟨⟨hx, hn⟩, hnot⟩
    by_cases hD : z.1 ∈ D
    · left
      exact ⟨hx, le_antisymm hn (not_lt.mp fun hlt => hnot ⟨hD, hlt⟩)⟩
    · exact Or.inr ⟨⟨hx, hD⟩, hn⟩
  · rintro (⟨hx, he⟩ | ⟨⟨hx, hD⟩, hn⟩)
    · exact ⟨⟨hx, he.le⟩, fun h => (ne_of_lt h.2) he⟩
    · exact ⟨⟨hx, hn⟩, fun h => hD h.1⟩

end HotSpots.Barrel
