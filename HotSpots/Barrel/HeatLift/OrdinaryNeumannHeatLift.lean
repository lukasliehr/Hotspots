import HotSpots.Barrel.HeatLift.RegularizedCylinderLift
import HotSpots.Barrel.HeatLift.RadialResidualBound

/-! The ordinary, unweighted Neumann heat and its regularized lift, with
continuous input and the dimension-uniform bound for the exact residual. -/
noncomputable section
set_option autoImplicit false
open MeasureTheory Set Metric Filter
open scoped Topology NNReal ENNReal

namespace HotSpots.OrdinaryNeumann
open WeightedSobolev Barrel ProductCylinder
variable {d : ℕ} {D : Set (Space d)}

abbrev weight (D : Set (Space d)) : Weight D := BoundedWeight.one (volume.restrict D)

theorem zero_lipschitz (D : Set (Space d)) : LipschitzOnWith 0 (fun _ : Space d => (0 : ℝ)) D :=
  LipschitzOnWith.of_dist_le_mul (by intros; simp)

theorem zero_convex (hD : IsBoundedConvexDomain D) : ConvexOn ℝ D (fun _ => (0 : ℝ)) :=
  convexOn_const 0 hD.2.2.2

theorem zero_density (D : Set (Space d)) :
    ∀ᵐ x ∂volume.restrict D, ((weight D).density x : ℝ) = Real.exp (-(0 : ℝ)) := by
  simp [weight,BoundedWeight.one]

variable (hd : 0 < d) (hD : IsBoundedConvexDomain D)
  [CompactSpace (closure D)] [IsFiniteMeasure (volume.restrict D)]
local notation "W0" => weight D
local notation "hL0" => zero_lipschitz D
local notation "hU0" => zero_convex hD
local notation "hw0" => zero_density D

def heat (t : ℝ) (phi : C(closure D,ℝ)) : C(closure D,ℝ) :=
  continuousHeatJet W0 hd hD.2.1 hD.2.2.1 hD.2.2.2 hD.1 hL0 hU0 hw0 0 t
    (closureInput W0 hD.2.1 hD.2.2.1 phi)

def value (lam eps t : ℝ) (phi : C(closure D,ℝ)) : C(closure D,ℝ) :=
  regularizedHeat W0 hd hD.2.1 hD.2.2.1 hD.2.2.2 hD.1 hL0 hU0 hw0 lam eps t
    (closureInput W0 hD.2.1 hD.2.2.1 phi)

def second (lam eps t : ℝ) (phi : C(closure D,ℝ)) : C(closure D,ℝ) :=
  regularizedHeatSecond W0 hd hD.2.1 hD.2.2.1 hD.2.2.2 hD.1 hL0 hU0 hw0 lam eps t
    (closureInput W0 hD.2.1 hD.2.2.1 phi)

theorem value_formula (lam eps t : ℝ) (phi : C(closure D,ℝ)) :
    value hd hD lam eps t phi = Real.exp (lam*t) • heat hd hD (t+eps) phi := rfl

def lift (p : ℕ) (lam eps T : ℝ) (phi : C(closure D,ℝ)) : Space (d+p) → ℝ :=
  timeLift (fun t => value hd hD lam eps t phi) (radialTime p T)

def correction (p : ℕ) (lam eps T : ℝ) (phi : C(closure D,ℝ)) : Space (d+p) → ℝ :=
  fun z => ‖fiberMap d p z‖ ^ 2 / (p : ℝ) ^ 2 *
    timeLift (fun t => second hd hD lam eps t phi) (radialTime p T) z

theorem cylinder_exists {p : ℕ} (hp : 0 < p) (lam : ℝ) {eps T : ℝ}
    (heps : 0 < eps) (hT : 0 < T) (phi : C(closure D,ℝ)) :
    ∃ r : ℝ≥0, Real.sqrt (2*T*p) < (r : ℝ) ∧
      MapsTo (radialTime p T) (closedBall 0 (r : ℝ)) (Icc (-eps/2) T) ∧
      HasH1Gradient (ProductCylinder.domain D (ball (0 : Space p) r))
        (lift hd hD p lam eps T phi) (gradient (lift hd hD p lam eps T phi)) ∧
      ∃ K : ℝ≥0, LipschitzOnWith K (lift hd hD p lam eps T phi)
        (ProductCylinder.domain (closure D) (closedBall (0 : Space p) r)) :=
  regularizedCylinder_exists W0 hd hD.2.1 hD.2.2.1 hD.2.2.2 hD.1 hL0 hU0 hw0 hp lam heps hT
    (closureInput W0 hD.2.1 hD.2.2.1 phi)

theorem residual_uniform_bound (lam : ℝ) {eps T : ℝ}
    (heps : 0 < eps) (hT : 0 < T) (phi : C(closure D,ℝ)) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ (p : ℕ), 0 < p → ∀ (lamp : ℝ) (z : Space (d+p)),
      baseMap d p z ∈ closure D → ‖fiberMap d p z‖ ^ 2 ≤ 2*T*p →
      ‖(lam-lamp) * lift hd hD p lam eps T phi z - correction hd hD p lam eps T phi z‖ ≤
        C * (|lamp-lam| + (p : ℝ)⁻¹) := by
  have hpos : ∀ t ∈ Icc (0 : ℝ) T, 0 < t+eps := by intro t ht; linarith [ht.1]
  obtain ⟨C,hC,hbound⟩ := regularizedHeatJets_compact_bound W0 hd hD.2.1 hD.2.2.1 hD.2.2.2
    hD.1 hL0 hU0 hw0 lam eps (closureInput W0 hD.2.1 hD.2.2.1 phi) isCompact_Icc hpos
  refine ⟨C*(1+2*T),by positivity,?_⟩
  intro p hp lamp z hx hz
  have ht : radialTime p T (fiberMap d p z) ∈ Icc (0 : ℝ) T := by
    have he : ‖fiberMap d p z‖ ^ 2 ≤ 2*(p : ℝ)*(T+0) := by nlinarith only [hz]
    simpa only [neg_zero] using radialTime_mem_strip hp T 0 he
  have hv : ‖lift hd hD p lam eps T phi z‖ ≤ C :=
    (closureExtend_norm_le _ _).trans ((hbound _ ht).1)
  have ha : ‖timeLift (fun t => second hd hD lam eps t phi) (radialTime p T) z‖ ≤ C :=
    (closureExtend_norm_le _ _).trans ((hbound _ ht).2.2)
  exact radial_residual_bound hp hT.le hC hz lam lamp hv ha

end HotSpots.OrdinaryNeumann
