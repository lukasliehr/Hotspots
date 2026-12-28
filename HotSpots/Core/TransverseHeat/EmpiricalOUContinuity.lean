import HotSpots.Core.TransverseHeat.EmpiricalOU

/-! Joint continuity of the actual spatial jets of the empirical OU field. -/
noncomputable section
set_option autoImplicit false
open Set Filter Laplacian
open scoped Topology ContDiff BigOperators
namespace HotSpots.EmpiricalOU
variable {n : ℕ} {f : ℝ → ℝ} (hf : ContDiff ℝ 2 f)
  {C D E : ℝ} (hC : 0 ≤ C) (hD : 0 ≤ D) (hE : 0 ≤ E)
  (hb : ∀ x, |f x| ≤ C) (hd : ∀ x, |deriv f x| ≤ D)
  (he : ∀ x, |deriv (deriv f) x| ≤ E)
include hf hC hD hE hb hd he

theorem scalar_deriv_continuous :
    Continuous (fun q : ℝ × ℝ => deriv (ScalarOU.value f q.1) q.2) := by
  simp only [ScalarOU.value_deriv hf hD hb hd]
  exact (ScalarOU.decay_continuous.comp continuous_fst).mul
    (ScalarOU.value_continuous (hf.continuous_deriv (by norm_num)) hd)

theorem scalar_second_continuous :
    Continuous (fun q : ℝ × ℝ => deriv (deriv (ScalarOU.value f q.1)) q.2) := by
  simp only [ScalarOU.value_second_deriv hf hD hE hb hd he]
  have hfd : ContDiff ℝ 1 (deriv f) := hf.deriv'
  exact ((ScalarOU.decay_continuous.comp continuous_fst).pow 2).mul
    (ScalarOU.value_continuous (hfd.continuous_deriv (by norm_num)) he)

theorem gradient_continuous : Continuous (fun q : ℝ × Space n => gradient (value f q.1) q.2) := by
  have heq : (fun q : ℝ × Space n => gradient (value f q.1) q.2) =
      fun q => WithLp.toLp 2 (fun i : Fin n => deriv (ScalarOU.value f q.1) (q.2 i) / n) := by
    funext q
    exact Empirical.gradient_average_of_hasDerivAt (fun i =>
      ((ScalarOU.value_spatial_contDiff hf hD hE hb hd he q.1).differentiable (by norm_num) (q.2 i)).hasDerivAt)
  rw [heq]
  apply (PiLp.continuousLinearEquiv 2 ℝ (fun _ : Fin n => ℝ)).symm.continuous.comp
  apply continuous_pi
  intro i
  exact ((scalar_deriv_continuous hf hC hD hE hb hd he).comp
    (continuous_fst.prodMk ((Empirical.coordinate i).continuous.comp continuous_snd))).div_const _

theorem hessian_action_continuous : Continuous
    (fun q : ℝ × Space n × Space n => fderiv ℝ (gradient (value f q.1)) q.2.1 q.2.2) := by
  have heq : (fun q : ℝ × Space n × Space n => fderiv ℝ (gradient (value f q.1)) q.2.1 q.2.2) =
      fun q => WithLp.toLp 2 (fun i : Fin n => deriv (deriv (ScalarOU.value f q.1)) (q.2.1 i) / n * q.2.2 i) := by
    funext q
    ext i
    exact Empirical.hessian_apply
      ((ScalarOU.value_spatial_contDiff hf hD hE hb hd he q.1).differentiable (by norm_num))
      (fun j => ((ScalarOU.value_spatial_contDiff hf hD hE hb hd he q.1).differentiable_deriv_two (q.2.1 j)).hasDerivAt) q.2.2 i
  rw [heq]
  apply (PiLp.continuousLinearEquiv 2 ℝ (fun _ : Fin n => ℝ)).symm.continuous.comp
  apply continuous_pi
  intro i
  exact (((scalar_second_continuous hf hC hD hE hb hd he).comp
    (continuous_fst.prodMk ((Empirical.coordinate i).continuous.comp continuous_snd.fst))).div_const _).mul
      ((Empirical.coordinate i).continuous.comp continuous_snd.snd)

theorem laplacian_continuous : Continuous (fun q : ℝ × Space n => (Δ (value f q.1)) q.2) := by
  have heq : (fun q : ℝ × Space n => (Δ (value f q.1)) q.2) =
      fun q => Empirical.average (deriv (deriv (ScalarOU.value f q.1))) q.2 := by
    funext q
    exact Empirical.laplacian_average (ScalarOU.value_spatial_contDiff hf hD hE hb hd he q.1) q.2
  rw [heq]
  unfold Empirical.average
  apply continuous_const.mul
  apply continuous_finsetSum
  intro i _
  exact (scalar_second_continuous hf hC hD hE hb hd he).comp
    (continuous_fst.prodMk ((Empirical.coordinate i).continuous.comp continuous_snd))

end HotSpots.EmpiricalOU
