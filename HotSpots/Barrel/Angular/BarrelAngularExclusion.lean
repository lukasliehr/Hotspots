import HotSpots.Barrel.Angular.BarrelDenseFormGap
import HotSpots.Barrel.Angular.FormProjectionEigen

/-! Low eigenvalues have no angular component. The argument applies to
every weak eigenfunction and does not assume simplicity. -/

noncomputable section
set_option autoImplicit false
open MeasureTheory Set Filter
open scoped ENNReal

namespace HotSpots.Barrel

open WeightedSobolev

variable {k p : ℕ} [NeZero p] (hp : 0 < p) {D : Set (Space k)} (W : BaseWeight D)
  (ho : IsOpen D) {R : Space k → ℝ} (hR : ContinuousOn R (closure D))
  (hb : Bornology.IsBounded D) (hd : SmoothGraphDensity (W.onBarrel p ho hR))

theorem angularDenseFormProjection_scalar_orthogonal (u v : graph (W.onBarrel p ho hR)) :
    inner ℝ (scalarMap (W.onBarrel p ho hR) (angularDenseFormProjection hp W ho hR hb hd u))
      (scalarMap (W.onBarrel p ho hR) (v - angularDenseFormProjection hp W ho hR hb hd v)) = 0 := by
  rw [map_sub, angularDenseFormProjection_scalar, angularDenseFormProjection_scalar]
  exact angularProjection_orthogonal hp ho hR W.measurable_ennDensity _ _

theorem angular_projection_eigen {μ : ℝ} {u : graph (W.onBarrel p ho hR)}
    (hu : IsFormEigenfunction (W.onBarrel p ho hR) μ u)
    (hne : scalarMap (W.onBarrel p ho hR) (angularDenseFormProjection hp W ho hR hb hd u) ≠ 0) :
    IsFormEigenfunction (W.onBarrel p ho hR) μ (angularDenseFormProjection hp W ho hR hb hd u) :=
  projection_eigenfunction (W.onBarrel p ho hR) (angularDenseFormProjection hp W ho hR hb hd)
    (angularDenseFormProjection_scalar_orthogonal hp W ho hR hb hd)
    (angularDenseFormProjection_energy_orthogonal hp W ho hR hb hd) hu hne

theorem angular_exclusion_form {μ Rstar : ℝ} (hRstar : 0 < Rstar)
    (hbound : ∀ x ∈ D, R x ≤ Rstar) {u : graph (W.onBarrel p ho hR)}
    (hu : IsFormEigenfunction (W.onBarrel p ho hR) μ u) (hμ : μ < ((p : ℝ) - 1) / Rstar ^ 2) :
    u = angularDenseFormProjection hp W ho hR hb hd u := by
  apply projection_exclusion (W.onBarrel p ho hR) (angularDenseFormProjection hp W ho hR hb hd)
    (angularDenseFormProjection_scalar_orthogonal hp W ho hR hb hd)
    (angularDenseFormProjection_energy_orthogonal hp W ho hR hb hd) (domain_open p ho hR)
    (fun v => angularDenseFormProjection_gap hp W ho hR hb hd v hRstar hbound) hμ
  intro v
  simpa only [variational_energy] using hu.2 v

include hp hb hd in
theorem angular_exclusion_radial {μ Rstar : ℝ} (hRstar : 0 < Rstar)
    (hbound : ∀ x ∈ D, R x ≤ Rstar) {u : graph (W.onBarrel p ho hR)}
    (hu : IsFormEigenfunction (W.onBarrel p ho hR) μ u) (hμ : μ < ((p : ℝ) - 1) / Rstar ^ 2) :
    ∃ g : Lp ℝ 2 (weightedPhysicalMeasure p D R W.ennDensity),
      (fun q => scalarMap (W.onBarrel p ho hR) u (angularAssembly k p q)) =ᵐ[
        (weightedPhysicalMeasure p D R W.ennDensity).prod (Polar.sphereProbability p)] (fun q => g q.1) := by
  apply (angularProjection_range hp ho hR W.measurable_ennDensity _).mp
  have h := congrArg (scalarMap (W.onBarrel p ho hR))
    (angular_exclusion_form hp W ho hR hb hd hRstar hbound hu hμ)
  rw [angularDenseFormProjection_scalar] at h
  exact h.symm

include hp hb hd in
theorem angular_exclusion_weak {μ Rstar : ℝ} (hRstar : 0 < Rstar)
    (hbound : ∀ x ∈ D, R x ≤ Rstar) {f : Space (k + p) → ℝ}
    (hf : Weighted.IsEigenfunction (W.onBarrel p ho hR) μ f)
    (hμ : μ < ((p : ℝ) - 1) / Rstar ^ 2) :
    ∃ g : Lp ℝ 2 (weightedPhysicalMeasure p D R W.ennDensity),
      (fun q => f (angularAssembly k p q)) =ᵐ[
        (weightedPhysicalMeasure p D R W.ennDensity).prod (Polar.sphereProbability p)] (fun q => g q.1) := by
  obtain ⟨u, hu, he⟩ := (isEigenfunction_iff (W.onBarrel p ho hR)).mp hf
  obtain ⟨g, hg⟩ := angular_exclusion_radial hp W ho hR hb hd hRstar hbound hu hμ
  exact ⟨g, ((weighted_angularAssembly_preserving hp ho hR W.measurable_ennDensity).quasiMeasurePreserving.ae_eq he).symm.trans hg⟩

include hp hb hd in
theorem angular_projection_weak_eigen {μ : ℝ} {f : Space (k + p) → ℝ}
    (hf : Weighted.IsEigenfunction (W.onBarrel p ho hR) μ f)
    (hne : 0 < ∫ z, (angularIntegral f z) ^ 2 ∂(W.onBarrel p ho hR).measure) :
    Weighted.IsEigenfunction (W.onBarrel p ho hR) μ (angularIntegral f) := by
  let V := W.onBarrel p ho hR
  obtain ⟨u, hu, he⟩ := (isEigenfunction_iff V).mp hf
  let v := angularDenseFormProjection hp W ho hR hb hd u
  have hv : scalarMap V v =ᵐ[V.measure] angularIntegral f :=
    angularProjection_of_representative hp ho hR W.measurable_ennDensity (scalarMap V u) he
  have hvn : scalarMap V v ≠ 0 := by
    apply (scalar_square_pos_iff V _).mp
    have hi := integral_congr_ae (hv.mono fun z hz => congrArg (fun t : ℝ => t ^ 2) hz)
    exact lt_of_lt_of_eq hne hi.symm
  exact (isEigenfunction_iff V).mpr ⟨v, angular_projection_eigen hp W ho hR hb hd hu hvn, hv⟩

end HotSpots.Barrel
