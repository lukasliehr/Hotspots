import HotSpots.Heat.Gradient.NeumannHeatGradient
import HotSpots.Heat.Gradient.NeumannEigenEssential

/-! The actual eigen heat identity transfers the sharp heat Lipschitz estimate. -/
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 800000
open MeasureTheory Set Filter
open scoped Topology NNReal

namespace HotSpots.WeightedSobolev
variable {d : ℕ} {D : Set (Space d)} (W : Weight D)
  (hd : 0 < d) (ho : IsOpen D) (hb : Bornology.IsBounded D) (hc : Convex ℝ D) (hn : D.Nonempty)

include ho hb hc hn in
theorem eigen_heat_lipschitz_at_time (hp : SmoothHeatPremise hd)
    {U : Space d → ℝ} {L : ℝ≥0} (hL : LipschitzOnWith L U D) (hUc : ConvexOn ℝ D U)
    (hw : ∀ᵐ x ∂volume.restrict D, (W.density x : ℝ) = Real.exp (-U x))
    {ν : ℝ} {u : graph W} (hu : IsFormEigenfunction W ν u)
    (t : ℝ≥0) (ht : 0 < t) {M : ℝ} (hM : 0 ≤ M)
    (hf : ∀ᵐ x ∂W.measure, ‖scalarMap W u x‖ ≤ M) :
    ClosureLipschitz W ⟨Real.exp (ν * (t : ℝ)) * M / Real.sqrt (2 * (t : ℝ)), by positivity⟩ M
      (scalarMap W u) := by
  obtain ⟨F, hF, _, he⟩ := convex_potential_heat_lipschitz W hd ho hb hc hn hp hL hUc hw t ht
    (scalarMap W u) hM hf
  have hheat : neumannHeat W hd ho hb hc hn t (scalarMap W u) =
      Real.exp (-(ν * (t : ℝ))) • scalarMap W u := by
    simpa only [neumannHeat, Spectral.heatFactor, neg_mul] using!
      Variational.heatOperator_eigenvector (scalarMap W) (convexSpectrum W hd ho hb hc hn)
        (scalarMap_norm_le_one W) t hu
  let G : Space d → ℝ := fun x => Real.exp (ν * (t : ℝ)) * F x
  have hrep : scalarMap W u =ᵐ[W.measure] G := by
    rw [hheat] at he
    filter_upwards [he, Lp.coeFn_smul (Real.exp (-(ν * (t : ℝ)))) (scalarMap W u)] with x hx hs
    have hfx : Real.exp (-(ν * (t : ℝ))) * scalarMap W u x = F x := hs.symm.trans hx
    change scalarMap W u x = Real.exp (ν * (t : ℝ)) * F x
    rw [← hfx, ← mul_assoc, ← Real.exp_add, add_neg_cancel, Real.exp_zero, one_mul]
  have hLip : LipschitzOnWith
      ⟨Real.exp (ν * (t : ℝ)) * M / Real.sqrt (2 * (t : ℝ)), by positivity⟩ G (closure D) := by
    apply LipschitzOnWith.of_dist_le_mul
    intro x hx y hy
    simp only [G, dist_eq_norm, ← mul_sub, norm_mul, Real.norm_eq_abs,
      abs_of_pos (Real.exp_pos _)]
    change Real.exp (ν * (t : ℝ)) * |F x - F y| ≤
      (Real.exp (ν * (t : ℝ)) * M / Real.sqrt (2 * (t : ℝ))) * ‖x - y‖
    calc
      Real.exp (ν * (t : ℝ)) * |F x - F y| ≤
          Real.exp (ν * (t : ℝ)) * (M / Real.sqrt (2 * (t : ℝ)) * ‖x - y‖) :=
        mul_le_mul_of_nonneg_left (hF.norm_sub_le hx hy) (Real.exp_pos _).le
      _ = _ := by ring
  refine ⟨G, hLip, ?_, hrep⟩
  apply DomainBasics.closure_norm_le_of_ae ho hLip.continuousOn
  apply W.ae_iff.mp
  filter_upwards [hrep, hf] with x hx hbnd
  rwa [hx] at hbnd

/-- The prescribed positive time gives precisely sqrt(e*lambda). -/
theorem eigen_gradient_coefficient {ν : ℝ} (hν : 0 < ν) :
    Real.exp (ν * (1 / (2 * ν))) / Real.sqrt (2 * (1 / (2 * ν))) = Real.sqrt (Real.exp 1 * ν) := by
  have he : ν * (1 / (2 * ν)) = 1 / 2 := by field_simp
  have hs : (Real.exp (1 / 2 : ℝ)) ^ 2 = Real.exp 1 := by
    rw [pow_two, ← Real.exp_add]
    norm_num
  rw [he]
  apply (sq_eq_sq₀ (by positivity) (Real.sqrt_nonneg _)).mp
  rw [div_pow, hs, Real.sq_sqrt (by positivity), Real.sq_sqrt (by positivity)]
  field_simp

include ho hb hc hn in
/-- Boundedness comes from the existing Nash estimate, with arbitrary multiplicity. -/
theorem actual_eigen_gradient_reduction (hp : SmoothHeatPremise hd)
    {U : Space d → ℝ} {L : ℝ≥0} (hL : LipschitzOnWith L U D) (hUc : ConvexOn ℝ D U)
    (hw : ∀ᵐ x ∂volume.restrict D, (W.density x : ℝ) = Real.exp (-U x))
    {ν : ℝ} (hν : 0 < ν) {u : graph W} (hu : IsFormEigenfunction W ν u) :
    ClosureLipschitz W
      ⟨Real.sqrt (Real.exp 1 * ν) * (eLpNorm (scalarMap W u) (⊤ : ENNReal) W.measure).toReal, by positivity⟩
      (eLpNorm (scalarMap W u) (⊤ : ENNReal) W.measure).toReal (scalarMap W u) := by
  have hm := actual_neumann_eigen_memLp_top W hd ho hb hc hn hu
  let t : ℝ≥0 := ⟨1 / (2 * ν), by positivity⟩
  have ht : 0 < t := by change (0 : ℝ) < 1 / (2 * ν); positivity
  have h := eigen_heat_lipschitz_at_time W hd ho hb hc hn hp hL hUc hw hu t ht
    ENNReal.toReal_nonneg (OrderL2.ae_norm_le_essential (scalarMap W u) hm)
  have he : Real.exp (ν * (t : ℝ)) * (eLpNorm (scalarMap W u) (⊤ : ENNReal) W.measure).toReal /
      Real.sqrt (2 * (t : ℝ)) =
      Real.sqrt (Real.exp 1 * ν) * (eLpNorm (scalarMap W u) (⊤ : ENNReal) W.measure).toReal := by
    have hcoef : Real.exp (ν * (t : ℝ)) / Real.sqrt (2 * (t : ℝ)) = Real.sqrt (Real.exp 1 * ν) :=
      eigen_gradient_coefficient hν
    rw [mul_div_right_comm, hcoef]
  simpa only [he] using h

end HotSpots.WeightedSobolev
