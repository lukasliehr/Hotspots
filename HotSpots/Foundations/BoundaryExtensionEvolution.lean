import HotSpots.Foundations.ParametricRadialExtension
import HotSpots.Foundations.EmpiricalOUContinuity
import HotSpots.Foundations.CompactPositiveEvolution

/-! The actual spherical OU extension as a differentiable curve of continuous functions. -/
noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 400000
open Set Filter Metric Laplacian
open scoped Topology ContDiff
namespace HotSpots.BoundaryEvolution
open RadialProjection
variable {n : ℕ} {f : ℝ → ℝ} (hf : ContDiff ℝ 2 f)
  {C D E : ℝ} (hC : 0 ≤ C) (hD : 0 ≤ D) (hE : 0 ≤ E)
  (hb : ∀ x, |f x| ≤ C) (hd : ∀ x, |deriv f x| ≤ D)
  (he : ∀ x, |deriv (deriv f) x| ≤ E)
  {R : ℝ} (hR : 0 < R)

def rate (f : ℝ → ℝ) (t : ℝ) (y : Space n) : ℝ :=
  (Δ (EmpiricalOU.value f t)) y - inner ℝ y (gradient (EmpiricalOU.value f t) y) / 4

include hf hC hD hE hb hd he in
theorem rate_continuous : Continuous (fun q : ℝ × Space n => rate f q.1 q.2) :=
  (EmpiricalOU.laplacian_continuous (n := n) hf hC hD hE hb hd he).sub
    ((continuous_snd.inner (EmpiricalOU.gradient_continuous (n := n) hf hC hD hE hb hd he)).div_const 4)

def valueMap (t : ℝ) : C(closure (ball (0 : Space n) R), ℝ) :=
  ⟨fun z => extension R (EmpiricalOU.value (n := n) f t) z.1,
    (extension_contDiff hR (EmpiricalOU.spatial_contDiff (n := n) hf hC hD hE hb hd he t)).continuous.comp continuous_subtype_val⟩

def rateMap (t : ℝ) : C(closure (ball (0 : Space n) R), ℝ) :=
  ⟨fun z => extension R (rate (n := n) f t) z.1,
    (extension_joint_continuous (n := n) (F := rate f) hR (rate_continuous (n := n) hf hC hD hE hb hd he)).comp
      (f := fun z : closure (ball (0 : Space n) R) => (t, z.val))
      (continuous_const.prodMk continuous_subtype_val)⟩

def lapMap (t : ℝ) : C(closure (ball (0 : Space n) R), ℝ) :=
  ⟨fun z => (Δ (extension R (EmpiricalOU.value (n := n) f t))) z.1,
    (Barrel.ambient_laplacian_continuous (extension_contDiff hR
      (EmpiricalOU.spatial_contDiff (n := n) hf hC hD hE hb hd he t))).comp continuous_subtype_val⟩

variable [CompactSpace (closure (ball (0 : Space n) R))]

theorem valueMap_continuous : Continuous (valueMap (n := n) hf hC hD hE hb hd he hR) := by
  apply ContinuousMap.continuous_of_continuous_uncurry
  change Continuous (fun q : ℝ × closure (ball (0 : Space n) R) => extension R (EmpiricalOU.value f q.1) q.2.val)
  exact (extension_joint_continuous (n := n) (F := EmpiricalOU.value f) hR (EmpiricalOU.continuous (n := n) hf hC hD hE hb hd he)).comp (f := fun q : ℝ × closure (ball (0 : Space n) R) => (q.1, q.2.val))
    (continuous_fst.prodMk (continuous_subtype_val.comp continuous_snd))

theorem rateMap_continuous : Continuous (rateMap (n := n) hf hC hD hE hb hd he hR) := by
  apply ContinuousMap.continuous_of_continuous_uncurry
  change Continuous (fun q : ℝ × closure (ball (0 : Space n) R) => extension R (rate f q.1) q.2.val)
  exact (extension_joint_continuous (n := n) (F := rate f) hR (rate_continuous (n := n) hf hC hD hE hb hd he)).comp (f := fun q : ℝ × closure (ball (0 : Space n) R) => (q.1, q.2.val))
    (continuous_fst.prodMk (continuous_subtype_val.comp continuous_snd))

theorem lapMap_continuous : Continuous (lapMap (n := n) hf hC hD hE hb hd he hR) := by
  apply ContinuousMap.continuous_of_continuous_uncurry
  change Continuous (fun q : ℝ × closure (ball (0 : Space n) R) => (Δ (extension R (EmpiricalOU.value f q.1))) q.2.val)
  exact (extension_laplacian_joint_continuous (n := n) (F := EmpiricalOU.value f) hR
    (EmpiricalOU.spatial_contDiff (n := n) hf hC hD hE hb hd he)
    (EmpiricalOU.continuous (n := n) hf hC hD hE hb hd he)
    (EmpiricalOU.gradient_continuous (n := n) hf hC hD hE hb hd he)
    (EmpiricalOU.hessian_action_continuous (n := n) hf hC hD hE hb hd he)
    (EmpiricalOU.laplacian_continuous (n := n) hf hC hD hE hb hd he)).comp (f := fun q : ℝ × closure (ball (0 : Space n) R) => (q.1, q.2.val))
      (continuous_fst.prodMk (continuous_subtype_val.comp continuous_snd))

theorem valueMap_pointwise_deriv {t : ℝ} (ht : 0 < t)
    (z : closure (ball (0 : Space n) R)) :
    HasDerivAt (fun s => valueMap hf hC hD hE hb hd he hR s z)
      (rateMap hf hC hD hE hb hd he hR t z) t :=
  (EmpiricalOU.equation hf hC hD hE hb hd he ht (project R z.1)).const_mul (cutoff R z.1)

theorem valueMap_hasDerivAt {t : ℝ} (ht : 0 < t) :
    HasDerivAt (valueMap (n := n) hf hC hD hE hb hd he hR)
      (rateMap hf hC hD hE hb hd he hR t) t :=
  CompactFunction.hasDerivAt_pos (valueMap_continuous hf hC hD hE hb hd he hR)
    (rateMap_continuous hf hC hD hE hb hd he hR)
    (fun _ ht z => valueMap_pointwise_deriv hf hC hD hE hb hd he hR ht z) ht

theorem valueMap_scalar_ac (L : C(closure (ball (0 : Space n) R), ℝ) →L[ℝ] ℝ)
    {T : ℝ} (hT : 0 ≤ T) :
    AbsolutelyContinuousOnInterval (fun t => L (valueMap hf hC hD hE hb hd he hR t)) 0 T :=
  CompactFunction.scalar_ac_pos (valueMap_continuous hf hC hD hE hb hd he hR)
    (rateMap_continuous hf hC hD hE hb hd he hR)
    (fun _ ht z => valueMap_pointwise_deriv hf hC hD hE hb hd he hR ht z) L hT

end HotSpots.BoundaryEvolution
