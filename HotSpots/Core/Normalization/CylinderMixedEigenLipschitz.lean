import HotSpots.Core.Normalization.CylinderNormalizedBounds

/-! Actual mixed eigenfunctions inherit the odd heat Lipschitz estimate. -/
noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 400000
open MeasureTheory Set Filter
open scoped NNReal
namespace HotSpots.Cylinder
open WeightedSobolev
variable {n : ℕ} {A : ℝ} {B : Set (Space n)} (hA : 0 < A) (ho : IsOpen B)
  (hb : Bornology.IsBounded B) (hc : Convex ℝ B) (hn : B.Nonempty)
  (W : Weight (slab (-A) A B))

theorem mixed_eigen_lipschitz_at_time
    (hsym : (fun z => W.density (reflection n z)) =ᵐ[volume.restrict (slab (-A) A B)] W.density)
    {U : Space (n + 1) → ℝ} {L : ℝ≥0}
    (hL : LipschitzOnWith L U (slab (-A) A B)) (hUc : ConvexOn ℝ (slab (-A) A B) U)
    (hw : ∀ᵐ z ∂volume.restrict (slab (-A) A B), (W.density z : ℝ) = Real.exp (-U z))
    {ev : ℝ} {u : mixedSpace hA ho hb hc hn (positiveWeight hA W)}
    (hu : Variational.IsEigenfunction (mixedInclusion hA ho hb hc hn (positiveWeight hA W)) ev u)
    (t : ℝ≥0) (ht : 0 < t) {M : ℝ} (hM : 0 ≤ M)
    (hf : ∀ᵐ z ∂(positiveWeight hA W).measure, ‖scalarMap (positiveWeight hA W) u.val z‖ ≤ M) :
    ClosureLipschitz (positiveWeight hA W)
      ⟨Real.exp (ev * (t : ℝ)) * M / Real.sqrt (2 * (t : ℝ)), by positivity⟩ M
      (scalarMap (positiveWeight hA W) u.val) := by
  let V := positiveWeight hA W
  obtain ⟨F, hF, _, he⟩ := mixedHeat_closure_lipschitz hA ho hb hc hn W hsym hL hUc hw t ht
    (scalarMap V u.val) hM hf
  have hheat : mixedHeat hA ho hb hc hn V t (scalarMap V u.val) =
      Real.exp (-(ev * (t : ℝ))) • scalarMap V u.val := by
    simpa only [mixedInclusion, ContinuousLinearMap.comp_apply,
      ContinuousLinearMap.restrict_apply, Spectral.heatFactor, neg_mul] using!
      mixedHeat_eigenfunction hA ho hb hc hn V t hu
  let G : Space (n + 1) → ℝ := fun z => Real.exp (ev * (t : ℝ)) * F z
  have hcancel (a r s : ℝ) (h : Real.exp (-a) * r = s) : r = Real.exp a * s := by
    rw [← h, ← mul_assoc, ← Real.exp_add, add_neg_cancel, Real.exp_zero, one_mul]
  have hrep : scalarMap V u.val =ᵐ[V.measure] G := by
    rw [hheat] at he
    filter_upwards [he, Lp.coeFn_smul (Real.exp (-(ev * (t : ℝ)))) (scalarMap V u.val)] with z hz hs
    have hez : Real.exp (-(ev * (t : ℝ))) * scalarMap V u.val z = F z := hs.symm.trans hz
    change scalarMap V u.val z = Real.exp (ev * (t : ℝ)) * F z
    exact hcancel _ _ _ hez
  have hLip : LipschitzOnWith
      ⟨Real.exp (ev * (t : ℝ)) * M / Real.sqrt (2 * (t : ℝ)), by positivity⟩ G
      (closure (domain A B)) := by
    apply LipschitzOnWith.of_dist_le_mul
    intro x hx y hy
    simp only [G, dist_eq_norm, ← mul_sub, norm_mul, Real.norm_eq_abs,
      abs_of_pos (Real.exp_pos _)]
    change Real.exp (ev * (t : ℝ)) * |F x - F y| ≤
      (Real.exp (ev * (t : ℝ)) * M / Real.sqrt (2 * (t : ℝ))) * ‖x - y‖
    calc
      _ ≤ Real.exp (ev * (t : ℝ)) * (M / Real.sqrt (2 * (t : ℝ)) * ‖x - y‖) :=
        mul_le_mul_of_nonneg_left (hF.norm_sub_le hx hy) (Real.exp_pos _).le
      _ = _ := by ring
  refine ⟨G, hLip, ?_, hrep⟩
  apply DomainBasics.closure_norm_le_of_ae (domain_open ho) hLip.continuousOn
  apply V.ae_iff.mp
  filter_upwards [hrep, hf] with z hz hbz
  rwa [hz] at hbz

end HotSpots.Cylinder
