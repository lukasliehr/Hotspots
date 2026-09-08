import HotSpots.Foundations.BarrelAngularExclusion
import HotSpots.Foundations.BarrelAngularThreshold
import HotSpots.Foundations.BarrelRadiusConvex

/-! Eventual radiality on the actual polynomial barrels, uniformly over
the whole eigenspace at each eigenvalue in the given family. -/

noncomputable section
set_option autoImplicit false
open MeasureTheory Set Filter
open scoped Topology ENNReal

namespace HotSpots.Barrel

open WeightedSobolev

def RadialEigenspace {k : ℕ} {D : Set (Space k)} (p : ℕ) (W : BaseWeight D)
    (ho : IsOpen D) {R : Space k → ℝ} (hR : ContinuousOn R (closure D)) (μ : ℝ) : Prop :=
  ∀ u : graph (W.onBarrel p ho hR), IsFormEigenfunction (W.onBarrel p ho hR) μ u →
    ∃ g : Lp ℝ 2 (weightedPhysicalMeasure p D R W.ennDensity),
      (fun q => scalarMap (W.onBarrel p ho hR) u (angularAssembly k p q)) =ᵐ[
        (weightedPhysicalMeasure p D R W.ennDensity).prod (Polar.sphereProbability p)] (fun q => g q.1)

theorem eventual_radial_eigenspace {k : ℕ} {D : Set (Space k)} (hD : IsBoundedConvexDomain D)
    (W : ℕ → BaseWeight D) {V : Space k → ℝ} (hV : ContinuousOn V (closure D))
    (hconv : ConvexOn ℝ (closure D) V) {M : ℝ} (hM : 0 ≤ M)
    (hbound : ∀ x ∈ closure D, 0 ≤ V x ∧ V x ≤ M) {T lam : ℝ} (hT : 0 < T)
    (hsep : 2 * T * lam < 1) {μ : ℕ → ℝ}
    (hlim : ∀ ε > 0, ∀ᶠ p in atTop, μ p < lam + ε) :
    ∀ᶠ p in atTop, ∀ u : graph ((W p).onBarrel p hD.2.1 (radius_continuousOn p T hV)),
      IsFormEigenfunction ((W p).onBarrel p hD.2.1 (radius_continuousOn p T hV)) (μ p) u →
      ∃ g : Lp ℝ 2 (weightedPhysicalMeasure p D (radius p T V) (W p).ennDensity),
        (fun q => scalarMap ((W p).onBarrel p hD.2.1 (radius_continuousOn p T hV)) u
          (angularAssembly k p q)) =ᵐ[
            (weightedPhysicalMeasure p D (radius p T V) (W p).ennDensity).prod (Polar.sphereProbability p)]
              (fun q => g q.1) := by
  obtain ⟨d, hd, he, ht⟩ := angularThreshold_eventual_separation hT hsep hlim
  filter_upwards [ht, (tendsto_natCast_atTop_atTop (R := ℝ)).eventually
    (eventually_gt_atTop (2 * M))] with p hp hMp
  let : NeZero p := ⟨ne_of_gt hp.1⟩
  have hpr : (0 : ℝ) < p := Nat.cast_pos.mpr hp.1
  intro u hu
  apply angular_exclusion_radial hp.1 (W p) hD.2.1 (radius_continuousOn p T hV) hD.2.2.1
    (radius_smoothGraphDensity (W p) hD hV hconv hM (fun x hx => (hbound x hx).2) hp.1 hMp hT)
    (show 0 < Real.sqrt (2 * T * p) from Real.sqrt_pos.mpr (by positivity))
    (fun x hx => radius_le_scale p T (hbound x (subset_closure hx)).1) hu
  rw [angularThreshold_sqrt hT hp.1]
  exact hp.2.2.2.1

theorem eventual_radial_eigenspace_of_limsup {k : ℕ} {D : Set (Space k)} (hD : IsBoundedConvexDomain D)
    (W : ℕ → BaseWeight D) {V : Space k → ℝ} (hV : ContinuousOn V (closure D))
    (hconv : ConvexOn ℝ (closure D) V) {M : ℝ} (hM : 0 ≤ M)
    (hbound : ∀ x ∈ closure D, 0 ≤ V x ∧ V x ≤ M) {T lam : ℝ} (hT : 0 < T)
    (hsep : 2 * T * lam < 1) {μ : ℕ → ℝ} (hμb : IsBoundedUnder (· ≤ ·) atTop μ)
    (hlim : limsup μ atTop ≤ lam) :
    ∀ᶠ p in atTop, RadialEigenspace p (W p) hD.2.1 (radius_continuousOn p T hV) (μ p) :=
  eventual_radial_eigenspace hD W hV hconv hM hbound hT hsep
    (fun _ hε => eventually_lt_add_pos_of_limsup_le hμb hlim hε)

theorem eventual_radial_eigenspace_of_extended_limsup {k : ℕ} {D : Set (Space k)}
    (hD : IsBoundedConvexDomain D) (W : ℕ → BaseWeight D) {V : Space k → ℝ}
    (hV : ContinuousOn V (closure D)) (hconv : ConvexOn ℝ (closure D) V) {M : ℝ} (hM : 0 ≤ M)
    (hbound : ∀ x ∈ closure D, 0 ≤ V x ∧ V x ≤ M) {T lam : ℝ} (hT : 0 < T)
    (hlam : 0 ≤ lam) (hsep : 2 * T * lam < 1) {μ : ℕ → ℝ}
    (hlim : limsup (fun p => ENNReal.ofReal (μ p)) atTop ≤ ENNReal.ofReal lam) :
    ∀ᶠ p in atTop, RadialEigenspace p (W p) hD.2.1 (radius_continuousOn p T hV) (μ p) := by
  apply eventual_radial_eigenspace hD W hV hconv hM hbound hT hsep
  intro ε hε
  have hpos : 0 < lam + ε := by linarith
  have hlt : ENNReal.ofReal lam < ENNReal.ofReal (lam + ε) :=
    (ENNReal.ofReal_lt_ofReal_iff hpos).mpr (by linarith)
  exact (eventually_lt_of_limsup_lt (hlim.trans_lt hlt)).mono fun _ h =>
    (ENNReal.ofReal_lt_ofReal_iff hpos).mp h

end HotSpots.Barrel
