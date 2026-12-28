import HotSpots.Barrel.HeatLift.RegularizedHeatSpatial
import HotSpots.Barrel.HeatLift.LipschitzCylinderTimeLift
import HotSpots.Barrel.HeatLift.BarrelRadialTime

/-! The actual regularized heat composition is a full weak pair on a
cylinder larger than the original barrel, with a Lipschitz closure value. -/
noncomputable section
set_option autoImplicit false
open MeasureTheory Set Metric Filter
open scoped Topology NNReal ENNReal

namespace HotSpots.WeightedSobolev
variable {d p : ℕ} {D : Set (Space d)} (W : Weight D) (hd : 0 < d)
  (ho : IsOpen D) (hb : Bornology.IsBounded D) (hc : Convex ℝ D) (hn : D.Nonempty)
  {U : Space d → ℝ} {L : ℝ≥0} (hL : LipschitzOnWith L U D) (hUc : ConvexOn ℝ D U)
  (hw : ∀ᵐ x ∂volume.restrict D, (W.density x : ℝ) = Real.exp (-U x))
variable [CompactSpace (closure D)] [IsFiniteMeasure (volume.restrict D)]
local notation "H" => regularizedHeat W hd ho hb hc hn hL hUc hw

def regularizedCylinder (p : ℕ) (lam eps T : ℝ) (f : ScalarL2 W) : Space (d + p) → ℝ :=
  ProductCylinder.timeLift (fun t => H lam eps t f) (Barrel.radialTime p T)

local notation "J" => regularizedCylinder W hd ho hb hc hn hL hUc hw

theorem regularizedCylinder_exists (hp : 0 < p) (lam : ℝ) {eps T : ℝ}
    (heps : 0 < eps) (hT : 0 < T) (f : ScalarL2 W) :
    ∃ r : ℝ≥0, Real.sqrt (2 * T * p) < (r : ℝ) ∧
      MapsTo (Barrel.radialTime p T) (closedBall 0 (r : ℝ)) (Icc (-eps / 2) T) ∧
      HasH1Gradient (ProductCylinder.domain D (ball (0 : Space p) r))
        (J p lam eps T f) (gradient (J p lam eps T f)) ∧
      ∃ K : ℝ≥0, LipschitzOnWith K (J p lam eps T f)
        (ProductCylinder.domain (closure D) (closedBall (0 : Space p) r)) := by
  let I := Icc (-eps / 2) T
  have hpos : ∀ t ∈ I, 0 < t + eps := by intro t ht; dsimp [I] at ht; linarith [ht.1]
  have hshift : ∀ t ∈ I, eps / 2 ≤ t + eps := by intro t ht; dsimp [I] at ht; linarith [ht.1]
  obtain ⟨Mt,hMt⟩ := regularizedHeat_time_lipschitz W hd ho hb hc hn hL hUc hw
    lam eps f isCompact_Icc (convex_Icc _ _) hpos
  obtain ⟨Mx,hMx⟩ := regularizedHeat_spatial_lipschitz W hd ho hb hc hn hL hUc hw
    lam eps f isCompact_Icc (half_pos heps) hshift
  obtain ⟨r,hr,hmap⟩ := Barrel.exists_enlarged_time_ball hp hT heps
  have hrad := Barrel.radialTime_lipschitz hp T r
  refine ⟨r,hr,hmap,?_,Mx + Mt * (r / (p : ℝ≥0)),?_⟩
  · exact ProductCylinder.timeLift_hasH1Gradient ho hb isOpen_ball isBounded_ball
      hMt hMx (hrad.mono ball_subset_closedBall) (hmap.mono_left ball_subset_closedBall)
  · exact ProductCylinder.timeLift_lipschitz Subset.rfl hMt hMx hrad hmap

end HotSpots.WeightedSobolev
