import HotSpots.Foundations.SlabContinuousTransverseHeat
import HotSpots.Foundations.ActualWingProfileAssembly
import HotSpots.Foundations.OrdinaryHeatLocalization
import HotSpots.Foundations.OrdinaryBallGaussianBridge

/-! The actual full-cylinder heat and its pointwise transverse domination principle. -/
noncomputable section
set_option autoImplicit false
set_option quotPrecheck false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1200000
open MeasureTheory Set Filter Metric
open scoped NNReal Topology
namespace HotSpots.Wing
open Cylinder WeightedSobolev
local instance wingHeatCompact (n : ℕ) (m : ℝ) : CompactSpace (closure (domain n m)) :=
  isCompact_iff_compactSpace.mp (domain_bounded n m).isCompact_closure
local instance wingHeatFinite (n : ℕ) (m : ℝ) : IsFiniteMeasure (volume.restrict (domain n m)) :=
  ⟨by simpa using (domain_bounded n m).measure_lt_top (μ := (volume : Measure (Space (n + 1))))⟩
local instance wingBallCompact (n : ℕ) (R : ℝ) : CompactSpace (closure (ball (0 : Space n) R)) :=
  isCompact_iff_compactSpace.mp isBounded_ball.isCompact_closure
local instance wingBallFinite (n : ℕ) (R : ℝ) : IsFiniteMeasure (volume.restrict (ball (0 : Space n) R)) :=
  ⟨by simpa using isBounded_ball.measure_lt_top (μ := (volume : Measure (Space n)))⟩

def heat {n : ℕ} {m : ℝ} (hn : 0 < n) (hm : 0 < m) (t : ℝ≥0) :
    C(closure (domain n m), ℝ) →L[ℝ] C(closure (domain n m), ℝ) :=
  continuousNeumannHeat (OrdinaryNeumann.weight (domain n m)) (Nat.succ_pos n)
    (domain_open n m) (domain_bounded n m) (slab_convex (convex_ball _ _)) (domain_nonempty hn hm)
    (OrdinaryNeumann.zero_lipschitz _) (OrdinaryNeumann.zero_convex (domain_isBoundedConvex hn hm))
    (OrdinaryNeumann.zero_density _) t

def transverseProjection {n : ℕ} {m : ℝ} : C(closure (domain n m), closure (GaussianBall.ouDomain n)) :=
  SlabTransverse.closureProjection

def transverseLift {n : ℕ} {m : ℝ} (f : C(closure (GaussianBall.ouDomain n), ℝ)) : C(closure (domain n m), ℝ) :=
  SlabTransverse.closureLift f

theorem heat_transverseLift {n : ℕ} {m : ℝ} (hn : 0 < n) (hm : 0 < m)
    (t : ℝ≥0) (f : C(closure (GaussianBall.ouDomain n), ℝ)) :
    heat hn hm t (transverseLift f) = transverseLift (OrdinaryBallHeat.heat hn (GaussianBall.radius_pos hn) t f) := by
  have hab : -4 - length m < 4 + length m := by linarith [length_pos hm]
  letI : CompactSpace (closure (slab (-4 - length m) (4 + length m) (ball (0 : Space n) (GaussianBall.radius n)))) := wingHeatCompact n m
  letI : IsFiniteMeasure (volume.restrict (slab (-4 - length m) (4 + length m) (ball (0 : Space n) (GaussianBall.radius n)))) := wingHeatFinite n m
  exact SlabTransverse.heat_closureLift hab isOpen_ball isBounded_ball (convex_ball _ _)
    (nonempty_ball.mpr (GaussianBall.radius_pos hn)) hn t f

theorem heat_const {n : ℕ} {m : ℝ} (hn : 0 < n) (hm : 0 < m) (t : ℝ≥0) (c : ℝ) :
    heat hn hm t (ContinuousMap.const _ c) = ContinuousMap.const _ c :=
  continuousNeumannHeat_const _ _ _ _ _ _ _ _ _ t c

theorem heat_order {n : ℕ} {m : ℝ} (hn : 0 < n) (hm : 0 < m) (t : ℝ≥0)
    (f g : C(closure (domain n m), ℝ)) (hfg : ∀ x, f x ≤ g x) :
    ∀ x, heat hn hm t f x ≤ heat hn hm t g x :=
  continuousNeumannHeat_order _ _ _ _ _ _ _ _ _ t f g hfg

theorem heat_abs_le_transverse {n : ℕ} {m : ℝ} (hn : 0 < n) (hm : 0 < m) (t : ℝ≥0)
    (f : C(closure (domain n m), ℝ)) (g : C(closure (GaussianBall.ouDomain n), ℝ)) (ε : ℝ)
    (hfg : ∀ x, |f x| ≤ g (transverseProjection x) + ε) (x : closure (domain n m)) :
    |heat hn hm t f x| ≤ OrdinaryBallHeat.heat hn (GaussianBall.radius_pos hn) t g (transverseProjection x) + ε := by
  let G : C(closure (domain n m), ℝ) := transverseLift g + ContinuousMap.const _ ε
  have hup := heat_order hn hm t f G (fun y => (le_abs_self _).trans (hfg y)) x
  have hlow := heat_order hn hm t (-f) G (fun y => (neg_le_abs _).trans (hfg y)) x
  have he : heat hn hm t G x = OrdinaryBallHeat.heat hn (GaussianBall.radius_pos hn) t g (transverseProjection x) + ε := by
    change heat hn hm t (transverseLift g + ContinuousMap.const _ ε) x = _
    rw [map_add, ContinuousMap.add_apply, heat_const, heat_transverseLift]
    rfl
  rw [he] at hup hlow
  rw [map_neg, ContinuousMap.neg_apply] at hlow
  exact abs_le.mpr ⟨by linarith, hup⟩

end HotSpots.Wing
