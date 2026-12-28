import HotSpots.Wings.Confinement.ContinuousWeightSquare
import HotSpots.Wings.Confinement.WingMassDecomposition
import HotSpots.Sobolev.Cylinder.WeightedDomainRestriction
import HotSpots.Sobolev.Compactness.WeightRestriction

/-! Actual core traces and the agreeing traces of the full right-wing restriction. -/

noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 800000
open MeasureTheory Set Filter Metric
open scoped NNReal

namespace HotSpots.Wing
open Cylinder WeightedSobolev

theorem restricted_weighted_trace_eq {d : ℕ} {a b c d' e f : ℝ} {B : Set (Space d)}
    (hab : a < b) (hcd : c < d') (hef : e < f)
    (ho : IsOpen B) (hb : Bornology.IsBounded B) (hc : Convex ℝ B) (hn : B.Nonempty)
    (W : Weight (slab a b B)) (V : Weight (slab c d' B))
    (hs1 : slab c d' B ⊆ slab a b B) (hs2 : slab e f B ⊆ slab a b B)
    (r1 r2 : Bool) (he : slabEndpoint c d' r1 = slabEndpoint e f r2) (u : graph W) :
    weightedSlabTrace hcd ho hb hc hn r1 V (restrictTo W V hs1 u) =
      slabTrace hef ho hb hc hn r2 (Sobolev.restrict hs2 (toBaseGraph W u)) := by
  exact (congrArg (slabTrace hcd ho hb hc hn r1) (restrictTo_toBase W V hs1 u)).trans
    (slab_restriction_trace_eq hab hcd hef ho hb hc hn hs1 hs2 r1 r2 he (toBaseGraph W u))

variable {n : ℕ} {c m : ℝ} (hc : 0 ≤ c) (hm : 0 < m)
  (hM : ∀ y : Space n, ‖y‖ ≤ 3 * Real.sqrt n → 4 * excessSum c y ≤ m ^ 2)
  (hn : 0 < n) {E : Space (n + 1) → ℝ} {K : ℝ≥0} (hE : LipschitzWith K E)

def coreGraph (ell : ℝ) : graph (weight hc hm hM hn hE ell) →L[ℝ] Sobolev.graph (CorePotential.core n) :=
  (Sobolev.restrict (core_subset_domain hm)).comp (toBaseGraph (weight hc hm hM hn hE ell))

def coreTrace (ell : ℝ) (right : Bool) :
    graph (weight hc hm hM hn hE ell) →L[ℝ] Lp ℝ 2 (volume.restrict (ball (0 : Space n) (2 * Real.sqrt n))) :=
  (slabTrace (by norm_num : (-4 : ℝ) < 4) isOpen_ball isBounded_ball (convex_ball 0 _)
    (nonempty_ball.mpr (CoreMarginal.radius_pos hn)) right).comp (coreGraph hc hm hM hn hE ell)

theorem coreGraph_scalar (ell : ℝ) (F : graph (weight hc hm hM hn hE ell)) :
    Sobolev.scalarMap _ (coreGraph hc hm hM hn hE ell F) =ᵐ[volume.restrict (CorePotential.core n)]
      scalarMap (weight hc hm hM hn hE ell) F :=
  (Sobolev.restrict_scalar (core_subset_domain hm) (toBaseGraph _ F)).trans
    (ae_restrict_of_ae_restrict_of_subset (core_subset_domain hm)
      ((weight hc hm hM hn hE ell).ae_iff.mp (scalar_toBaseGraph_ae _ F)))

theorem coreGraph_gradient (ell : ℝ) (F : graph (weight hc hm hM hn hE ell)) :
    Sobolev.gradientMap _ (coreGraph hc hm hM hn hE ell F) =ᵐ[volume.restrict (CorePotential.core n)]
      gradientMap (weight hc hm hM hn hE ell) F :=
  (Sobolev.restrict_gradient (core_subset_domain hm) (toBaseGraph _ F)).trans
    (ae_restrict_of_ae_restrict_of_subset (core_subset_domain hm)
      ((weight hc hm hM hn hE ell).ae_iff.mp (gradient_toBaseGraph_ae _ F)))

def attachingMass (ell : ℝ) (right : Bool) (F : graph (weight hc hm hM hn hE ell)) : ℝ :=
  ∫ y in ball (0 : Space n) (2 * Real.sqrt n),
    coreDensity E (point n (slabEndpoint (-4) 4 right, y)) * coreTrace hc hm hM hn hE ell right F y ^ 2

def rightWeight (ell : ℝ) : Weight (rightDomain n m) :=
  (weight hc hm hM hn hE ell).restrictDomain (right_subset_domain hm)

def rightGraph (ell : ℝ) : graph (weight hc hm hM hn hE ell) →L[ℝ] graph (rightWeight hc hm hM hn hE ell) :=
  restrictTo (weight hc hm hM hn hE ell) (rightWeight hc hm hM hn hE ell) (right_subset_domain hm)

theorem rightGraph_trace (ell : ℝ) (F : graph (weight hc hm hM hn hE ell)) :
    weightedSlabTrace (by linarith [length_pos hm] : (4 : ℝ) < 4 + length m)
      isOpen_ball isBounded_ball (convex_ball 0 _) (nonempty_ball.mpr (CoreMarginal.radius_pos hn))
      false (rightWeight hc hm hM hn hE ell) (rightGraph hc hm hM hn hE ell F) =
    coreTrace hc hm hM hn hE ell true F := by
  exact restricted_weighted_trace_eq (by linarith [length_pos hm] : -4 - length m < 4 + length m)
    (by linarith [length_pos hm] : (4 : ℝ) < 4 + length m) (by norm_num : (-4 : ℝ) < 4)
    isOpen_ball isBounded_ball (convex_ball 0 _) (nonempty_ball.mpr (CoreMarginal.radius_pos hn))
    (weight hc hm hM hn hE ell) (rightWeight hc hm hM hn hE ell) (right_subset_domain hm)
    (core_subset_domain hm) false true rfl F

theorem coreTrace_integrable (ell : ℝ) (right : Bool) (F : graph (weight hc hm hM hn hE ell)) :
    IntegrableOn (fun y => coreDensity E (point n (slabEndpoint (-4) 4 right, y)) *
      coreTrace hc hm hM hn hE ell right F y ^ 2) (ball (0 : Space n) (2 * Real.sqrt n)) := by
  apply continuous_weight_square_integrable isOpen_ball isBounded_ball _ (Lp.memLp _)
  exact ((Real.continuous_exp.comp hE.continuous.neg).comp
    ((point n).continuous.comp (continuous_const.prodMk continuous_id))).continuousOn

theorem attachingMass_nonneg (ell : ℝ) (right : Bool) (F : graph (weight hc hm hM hn hE ell)) :
    0 ≤ attachingMass hc hm hM hn hE ell right F :=
  integral_nonneg fun _ => mul_nonneg (Real.exp_pos _).le (sq_nonneg _)

end HotSpots.Wing
