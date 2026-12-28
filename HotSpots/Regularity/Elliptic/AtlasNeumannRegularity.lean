import HotSpots.Regularity.Elliptic.BoundaryChartRegularity
import HotSpots.Regularity.Elliptic.InteriorChartRegularity
import HotSpots.Regularity.Elliptic.AtlasDomainGeometry
import HotSpots.Regularity.Elliptic.FiniteChartWeakOrder
import HotSpots.Regularity.Elliptic.RegularSublevelAtlas

/-! Global finite Sobolev regularity for the actual full weighted Neumann
equation, by constructed local chart estimates and a finite smooth partition. -/
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 800000
open MeasureTheory Set Filter
open scoped ContDiff

namespace HotSpots
open WeakArray
variable {n m : ℕ} {ι : Type*} [Fintype ι] {D : Set (Space (n + 1))}
  {w u F : Space (n + 1) → ℝ} {Du : Space (n + 1) → Space (n + 1)}

theorem FiniteBoxAtlas.neumann_finite_order (C : FiniteBoxAtlas ι n D)
    (hD : IsOpen D) (hbD : Bornology.IsBounded D)
    (hw : ContDiff ℝ ∞ w) (hp : ∀ x, 0 < w x)
    (hu : HasH1Gradient D u Du) (hF : RawOrder D m F) (heq : NeumannEquation D w Du F) :
    RawOrder D (m + 2) u := by
  apply C.extensionCover.rawOrder_of_charts hD hbD
  intro i
  change RawOrder (chartBox n (C.boundary i) (C.radius i / 2)) (m + 2)
    (u ∘ (C.coordinate i).homeomorph)
  have hr : 0 < C.radius i / 2 := half_pos (C.radius_pos i)
  have hrR : C.radius i / 2 < C.radius i := by linarith [C.radius_pos i]
  cases hb : C.boundary i
  · simp only [chartBox, hb, Bool.false_eq_true, ↓reduceIte]
    exact neumann_interior_chart_finite_order (C.coordinate i) hD hbD hw hp hu hF heq hr hrR
      (by simpa only [chartBox, hb, Bool.false_eq_true, ↓reduceIte] using C.physical_inside i)
      (by simpa only [chartBox, hb, Bool.false_eq_true, ↓reduceIte] using C.physical_cover i)
  · simp only [chartBox, hb, ↓reduceIte]
    exact neumann_boundary_chart_finite_order (C.coordinate i) hD hbD hw hp hu hF heq hr hrR
      (by simpa only [chartBox, hb, ↓reduceIte] using C.physical_inside i)
      (by simpa only [chartBox, hb, ↓reduceIte] using C.physical_cover i)

theorem regular_sublevel_neumann_finite_order {q : Space (n + 1) → ℝ} {c : ℝ}
    (hq : ContDiff ℝ ∞ q) (hb : Bornology.IsBounded {y | q y < c})
    (hr : ∀ x, q x = c → gradient q x ≠ 0)
    (hw : ContDiff ℝ ∞ w) (hp : ∀ x, 0 < w x)
    (hu : HasH1Gradient {y | q y < c} u Du) (hF : RawOrder {y | q y < c} m F)
    (heq : NeumannEquation {y | q y < c} w Du F) : RawOrder {y | q y < c} (m + 2) u := by
  obtain ⟨k, ⟨C⟩⟩ := exists_regular_sublevel_atlas hq hb hr
  exact C.neumann_finite_order (isOpen_lt hq.continuous continuous_const) hb hw hp hu hF heq

end HotSpots
