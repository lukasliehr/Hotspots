import HotSpots.Foundations.BoundaryExtensionEvolution
import HotSpots.Foundations.NeumannContinuousForcing

/-! Duhamel for the actual empirical OU extension and the ordinary ball heat. -/
noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 600000
open MeasureTheory Set Filter Metric Laplacian
open scoped Topology ContDiff NNReal
namespace HotSpots.BoundaryEvolution
open WeightedSobolev RadialProjection
variable {n : ℕ} {f : ℝ → ℝ} (hf : ContDiff ℝ 2 f)
  {C D E : ℝ} (hC : 0 ≤ C) (hD : 0 ≤ D) (hE : 0 ≤ E)
  (hb : ∀ x, |f x| ≤ C) (hd : ∀ x, |deriv f x| ≤ D)
  (he : ∀ x, |deriv (deriv f) x| ≤ E)
  {R : ℝ} (hR : 0 < R)
variable [CompactSpace (closure (ball (0 : Space n) R))]
  [IsFiniteMeasure (volume.restrict (ball (0 : Space n) R))]
local notation "W" => OrdinaryNeumann.weight (ball (0 : Space n) R)
local notation "J" => closureInput W isOpen_ball isBounded_ball
local notation "V" => valueMap (n := n) hf hC hD hE hb hd he hR
local notation "Vt" => rateMap (n := n) hf hC hD hE hb hd he hR
local notation "VL" => lapMap (n := n) hf hC hD hE hb hd he hR

def pair (t : ℝ) : graph W :=
  Dirichlet.smoothPair isOpen_ball isBounded_ball (extension R (EmpiricalOU.value f t))
    ((extension_contDiff hR (EmpiricalOU.spatial_contDiff hf hC hD hE hb hd he t)).of_le (by norm_num))

theorem pair_scalar (t : ℝ) : scalarMap W (pair hf hC hD hE hb hd he hR t) = J (V t) := by
  apply Lp.ext
  filter_upwards [Dirichlet.smoothPair_scalar isOpen_ball isBounded_ball
    (extension R (EmpiricalOU.value (n := n) f t))
    ((extension_contDiff hR (EmpiricalOU.spatial_contDiff hf hC hD hE hb hd he t)).of_le (by norm_num)),
    closureInput_ae W isOpen_ball isBounded_ball (V t),
    (W).ae_iff.mpr (ae_restrict_mem isOpen_ball.measurableSet)] with x hx hy hxD
  dsimp only [pair]
  rw [hx, hy, closureExtend_apply _ (subset_closure hxD)]
  rfl

theorem pair_energy (hbig : 4 ≤ R ^ 2) (t : ℝ) (u : graph W) :
    energy W (pair hf hC hD hE hb hd he hR t) u = -inner ℝ (J (VL t)) (scalarMap W u) := by
  apply tangential_energy hR hbig
    (extension_contDiff hR (EmpiricalOU.spatial_contDiff hf hC hD hE hb hd he t))
    (fun z hz => extension_radial_derivative_zero hR
      ((EmpiricalOU.spatial_contDiff hf hC hD hE hb hd he t).differentiable (by norm_num)) hz)
  filter_upwards [closureInput_ae W isOpen_ball isBounded_ball (VL t),
    (W).ae_iff.mpr (ae_restrict_mem isOpen_ball.measurableSet)] with x hx hxD
  rw [hx, closureExtend_apply _ (subset_closure hxD)]
  rfl

theorem duhamel (hn : 0 < n) (hbig : 4 ≤ R ^ 2) {T : ℝ} (hT : 0 ≤ T) :
    V T = OrdinaryBallHeat.heat hn hR T.toNNReal (V 0) +
      ∫ r in (0 : ℝ)..T, OrdinaryBallHeat.heat hn hR (T - r).toNNReal (Vt r - VL r) := by
  apply continuousNeumannHeat_duhamel W hn isOpen_ball isBounded_ball (convex_ball _ _)
    (nonempty_ball.mpr hR) (OrdinaryNeumann.zero_lipschitz _)
    (OrdinaryNeumann.zero_convex (OrdinaryBallHeat.domain_isBoundedConvex hR))
    (OrdinaryNeumann.zero_density _) (pair hf hC hD hE hb hd he hR) V (fun r => Vt r - VL r)
    (pair_scalar hf hC hD hE hb hd he hR)
    ((rateMap_continuous hf hC hD hE hb hd he hR).sub (lapMap_continuous hf hC hD hE hb hd he hR)) hT
  · intro u
    have hh := valueMap_scalar_ac hf hC hD hE hb hd he hR
      ((innerSL ℝ (scalarMap W u)).comp J) hT
    have hfun : (fun r => inner ℝ (scalarMap W (pair hf hC hD hE hb hd he hR r)) (scalarMap W u)) =
        fun r => ((innerSL ℝ (scalarMap W u)).comp J) (V r) := by
      funext r
      rw [pair_scalar]
      exact real_inner_comm _ _
    rw [hfun]
    exact hh
  · intro u
    have hne : ∀ᵐ r : ℝ ∂volume, r ≠ 0 := by simp [ae_iff]
    filter_upwards [hne] with r hr hrT
    have hrpos : 0 < r := lt_of_le_of_ne ((uIcc_of_le hT ▸ hrT).1) hr.symm
    have hh := ((innerSL ℝ (scalarMap W u)).comp J).hasFDerivAt.comp_hasDerivAt r
      (valueMap_hasDerivAt hf hC hD hE hb hd he hR hrpos)
    have hfun : (fun s => inner ℝ (scalarMap W (pair hf hC hD hE hb hd he hR s)) (scalarMap W u)) =
        fun s => ((innerSL ℝ (scalarMap W u)).comp J) (V s) := by
      funext s
      rw [pair_scalar]
      exact real_inner_comm _ _
    rw [hfun, pair_energy hf hC hD hE hb hd he hR hbig, map_sub, inner_sub_left,
      sub_neg_eq_add, sub_add_cancel]
    change HasDerivAt (fun s => ((innerSL ℝ (scalarMap W u)).comp J) (V s))
      (inner ℝ (scalarMap W u) (J (Vt r))) r at hh
    rw [← real_inner_comm (scalarMap W u) (J (Vt r))] at hh
    exact hh

end HotSpots.BoundaryEvolution
