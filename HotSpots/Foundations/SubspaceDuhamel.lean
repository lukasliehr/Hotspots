import HotSpots.Foundations.FormForcedEvolution
import HotSpots.Foundations.MixedResolvent

/-! Duhamel for an actual graph subspace, using explicit nonnegative
spectral values to avoid unfolding concrete operator-norm instances. -/
noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 400000
open MeasureTheory Set Filter
open scoped Topology NNReal
namespace HotSpots.WeightedSobolev
variable {d : ℕ} {D : Set (Space d)} (W : Weight D)
  (S : Submodule ℝ (graph (d := d) (K := D) W)) [CompleteSpace S]
  (s : CompactSpectrum.OrderedData (H := ScalarL2 (d := d) (K := D) W)
    (Variational.resolvent (V := S) (H := ScalarL2 (d := d) (K := D) W) (subspaceScalarMap (d := d) (K := D) W S)))
  (hlam : ∀ i, 0 ≤ Variational.formValue (V := S) (H := ScalarL2 (d := d) (K := D) W) (subspaceScalarMap (d := d) (K := D) W S) s i)

omit s hlam in
theorem subspace_eigen_pairing (ev : ℝ) (z : S)
    (hz : Variational.IsEigenfunction (V := S) (H := ScalarL2 (d := d) (K := D) W)
      (subspaceScalarMap W S) ev z) (v : S) :
    energy W v.val z.val = ev * inner ℝ (scalarMap W v.val) (scalarMap W z.val) := by
  have he : energy W z.val v.val = ev * inner ℝ (scalarMap W z.val) (scalarMap W v.val) :=
    (subspace_variational_energy W S z v).symm.trans (hz.2 v)
  rw [energy_symm, real_inner_comm (scalarMap W v.val) (scalarMap W z.val)] at he
  exact he

theorem subspace_stationary_duhamel (μ : ℝ) (u : S) (R : ScalarL2 (d := d) (K := D) W)
    (hu : ∀ v : S, energy (d := d) (K := D) W u.val v.val = inner ℝ (μ • scalarMap (d := d) (K := D) W u.val - R) (scalarMap (d := d) (K := D) W v.val))
    {t : ℝ} (ht : 0 ≤ t) :
    Real.exp (μ * t) • Spectral.heat s.basis
      (Variational.formValue (V := S) (H := ScalarL2 (d := d) (K := D) W) (subspaceScalarMap (d := d) (K := D) W S) s) hlam
      t.toNNReal (scalarMap (d := d) (K := D) W u.val) - scalarMap (d := d) (K := D) W u.val =
      ∫ r in (0 : ℝ)..t, Real.exp (μ * r) • Spectral.heat s.basis
        (Variational.formValue (V := S) (H := ScalarL2 (d := d) (K := D) W) (subspaceScalarMap (d := d) (K := D) W S) s) hlam r.toNNReal R := by
  apply Spectral.stationary_duhamel s.basis _ hlam μ (scalarMap (d := d) (K := D) W u.val) R _ ht
  apply Variational.residual_coefficient (V := S) (H := ScalarL2 (d := d) (K := D) W) (subspaceScalarMap (d := d) (K := D) W S) s μ u R
  intro v
  exact (subspace_variational_energy (d := d) (K := D) W S u v).trans (hu v)

theorem subspace_time_dependent_duhamel (u : ℝ → S) (F : ℝ → ScalarL2 (d := d) (K := D) W)
    {T : ℝ} (hT : 0 ≤ T) (hF : IntervalIntegrable F volume 0 T)
    (hu : ∀ v : S, AbsolutelyContinuousOnInterval
      (fun r => inner ℝ (scalarMap (d := d) (K := D) W (u r).val) (scalarMap (d := d) (K := D) W v.val)) 0 T)
    (hweak : ∀ v : S, ∀ᵐ r ∂volume, r ∈ uIcc 0 T →
      HasDerivAt (fun t => inner ℝ (scalarMap (d := d) (K := D) W (u t).val) (scalarMap (d := d) (K := D) W v.val))
        (inner ℝ (F r) (scalarMap (d := d) (K := D) W v.val) - energy (d := d) (K := D) W (u r).val v.val) r) :
    scalarMap (d := d) (K := D) W (u T).val = Spectral.heat s.basis
      (Variational.formValue (V := S) (H := ScalarL2 (d := d) (K := D) W) (subspaceScalarMap (d := d) (K := D) W S) s) hlam
      T.toNNReal (scalarMap (d := d) (K := D) W (u 0).val) +
      ∫ r in (0 : ℝ)..T, Spectral.heat s.basis
        (Variational.formValue (V := S) (H := ScalarL2 (d := d) (K := D) W) (subspaceScalarMap (d := d) (K := D) W S) s) hlam
        (T - r).toNNReal (F r) := by
  let z : ℕ → S := Variational.formVector (V := S) (H := ScalarL2 W) (subspaceScalarMap W S) s
  let lam : ℕ → ℝ := Variational.formValue (V := S) (H := ScalarL2 W) (subspaceScalarMap W S) s
  have hscalar (i : ℕ) : scalarMap W (z i).val = s.basis i :=
    Variational.formVector_scalar (V := S) (H := ScalarL2 W) (subspaceScalarMap W S) s i
  have henergy (v : S) (i : ℕ) : energy W v.val (z i).val =
      lam i * inner ℝ (scalarMap W v.val) (s.basis i) := by
    have hh := subspace_eigen_pairing W S (lam i) (z i)
      (Variational.formVector_eigen (V := S) (H := ScalarL2 W) (subspaceScalarMap W S) s i) v
    exact hh.trans (congrArg (fun w : ScalarL2 W => lam i * inner ℝ (scalarMap W v.val) w) (hscalar i))
  apply Spectral.time_dependent_duhamel (u := fun r => scalarMap W (u r).val) (F := F)
    s.basis lam hlam hT hF
  · intro i
    exact Eq.mp (congrArg (fun w : ScalarL2 W => AbsolutelyContinuousOnInterval
      (fun r => inner ℝ (scalarMap W (u r).val) w) 0 T) (hscalar i)) (hu (z i))
  · intro i
    filter_upwards [hweak (z i)] with r hr hmem
    exact Eq.mp (congrArg₂ (fun (w : ScalarL2 W) (e : ℝ) =>
      HasDerivAt (fun t => inner ℝ (scalarMap W (u t).val) w) (inner ℝ (F r) w - e) r)
      (hscalar i) (henergy (u r) i)) (hr hmem)

end HotSpots.WeightedSobolev
