import HotSpots.Barrel.RadialSpectrum.BarrelPolynomialGeometry
import HotSpots.Core.Interval.FormSimpleEigenspace

/-! The constructed normalized spectrum has exactly the original unweighted
Neumann eigenfunctions, firstness and almost-everywhere simplicity. -/

noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 800000
open MeasureTheory Set Filter

namespace HotSpots.Barrel
open WeightedSobolev

theorem one_eigen_iff {k p : ℕ} {D : Set (Space k)} (ho : IsOpen D)
    {R : Space k → ℝ} (hR : ContinuousOn R (closure D)) {μ : ℝ} {f : Space (k + p) → ℝ} :
    Weighted.IsEigenfunction ((BaseWeight.one D).onBarrel p ho hR) μ f ↔
      IsNeumannEigenfunction (domain p D R) μ f := by
  unfold Weighted.IsEigenfunction IsNeumannEigenfunction
  rw [BaseWeight.one_measure]

theorem simple_of_form {d : ℕ} {U : Set (Space d)} (W : Weight U) (lam : ℝ) (u : graph W)
    (hu : IsFormEigenfunction W lam u)
    (hdim : Module.finrank ℝ (Variational.formEigenspace (scalarMap W) lam) = 1)
    (hiff : ∀ ν f, Weighted.IsEigenfunction W ν f ↔ IsNeumannEigenfunction U ν f)
    (hfirst : IsFirstNeumannEigenfunction U lam (scalarMap W u)) :
    IsSimpleFirstNeumannEigenfunction U lam (scalarMap W u) := by
  refine ⟨hfirst, ?_⟩
  intro f hf
  obtain ⟨v, hv, hrep⟩ := (isEigenfunction_iff W).mp ((hiff _ _).mpr hf)
  let u' : Variational.formEigenspace (scalarMap W) lam :=
    ⟨u, (Variational.mem_formEigenspace _ _ _).mpr hu.2⟩
  let v' : Variational.formEigenspace (scalarMap W) lam :=
    ⟨v, (Variational.mem_formEigenspace _ _ _).mpr hv.2⟩
  have hne : u' ≠ 0 := by
    intro hz
    have he : u = 0 := congrArg Subtype.val hz
    exact hu.1 (by rw [he, map_zero])
  obtain ⟨c, hc⟩ := exists_smul_eq_of_finrank_eq_one hdim hne v'
  have he : c • u = v := congrArg Subtype.val hc
  refine ⟨c, W.base_absolutelyContinuous.ae_eq ?_⟩
  have hs : scalarMap W v = c • scalarMap W u := by rw [← he, map_smul]
  rw [hs] at hrep
  filter_upwards [hrep, Lp.coeFn_smul c (scalarMap W u)] with x hx hcx
  exact hx.symm.trans hcx

namespace PolynomialBase
variable {k : ℕ} {D : Set (Space k)} (B : PolynomialBase D)
  {T : ℝ} (hT : 0 < T) (p : ℕ) (hp : 0 < p) (hMp : 2 * B.M < (p : ℝ))

theorem barrel_eigen_iff {μ : ℝ} {f : Space (k + p) → ℝ} :
    Weighted.IsEigenfunction (B.barrelWeight hT p hp hMp) μ f ↔
      IsNeumannEigenfunction (Barrel.domain p D (radius p T B.potential)) μ f := by
  let := bounded_domain_finite (B.barrel_domain hT p hp hMp).2.2.1
  change Weighted.IsEigenfunction
    (((BaseWeight.one D).onBarrel p B.domain.2.1 (radius_continuousOn p T B.continuous)).normalize
      (BaseWeight.barrel_volume_ne_zero p B.domain.2.1 (radius_continuousOn p T B.continuous)
        (B.barrel_domain hT p hp hMp).1)) μ f ↔ _
  rw [Weighted.isEigenfunction_normalize_iff, one_eigen_iff]

theorem barrel_form_first (u : graph (B.barrelWeight hT p hp hMp))
    (hu : IsFormEigenfunction (B.barrelWeight hT p hp hMp) (B.barrelValue hT p hp hMp) u) :
    IsFirstNeumannEigenfunction (Barrel.domain p D (radius p T B.potential))
      (B.barrelValue hT p hp hMp) (scalarMap (B.barrelWeight hT p hp hMp) u) := by
  refine ⟨B.barrelValue_pos hT p hp hMp, (B.barrel_eigen_iff hT p hp hMp).mp
    ((isEigenfunction_iff _).mpr ⟨u, hu, .rfl⟩), ?_⟩
  intro ν f hν hf
  exact convexSpectrum_first_le _ (by omega : 0 < k + p)
    (B.barrel_domain hT p hp hMp).2.1 (B.barrel_domain hT p hp hMp).2.2.1
    (B.barrel_domain hT p hp hMp).2.2.2 (B.barrel_domain hT p hp hMp).1 hν
    ((B.barrel_eigen_iff hT p hp hMp).mpr hf)

theorem barrel_form_simple (u : graph (B.barrelWeight hT p hp hMp))
    (hu : IsFormEigenfunction (B.barrelWeight hT p hp hMp) (B.barrelValue hT p hp hMp) u)
    (hdim : Module.finrank ℝ (Variational.formEigenspace
      (scalarMap (B.barrelWeight hT p hp hMp)) (B.barrelValue hT p hp hMp)) = 1) :
    IsSimpleFirstNeumannEigenfunction (Barrel.domain p D (radius p T B.potential))
      (B.barrelValue hT p hp hMp) (scalarMap (B.barrelWeight hT p hp hMp) u) := by
  let W := B.barrelWeight hT p hp hMp
  let lam := B.barrelValue hT p hp hMp
  refine ⟨B.barrel_form_first hT p hp hMp u hu, ?_⟩
  intro f hf
  obtain ⟨v, hv, hrep⟩ := (isEigenfunction_iff W).mp ((B.barrel_eigen_iff hT p hp hMp).mpr hf)
  let u' : Variational.formEigenspace (scalarMap W) lam :=
    ⟨u, (Variational.mem_formEigenspace _ _ _).mpr hu.2⟩
  let v' : Variational.formEigenspace (scalarMap W) lam :=
    ⟨v, (Variational.mem_formEigenspace _ _ _).mpr hv.2⟩
  have hne : u' ≠ 0 := by
    intro hz
    have he : u = 0 := congrArg Subtype.val hz
    exact hu.1 (by rw [he, map_zero])
  obtain ⟨c, hc⟩ := exists_smul_eq_of_finrank_eq_one hdim hne v'
  have he : c • u = v := congrArg Subtype.val hc
  refine ⟨c, W.base_absolutelyContinuous.ae_eq ?_⟩
  have hs : scalarMap W v = c • scalarMap W u := by rw [← he, map_smul]
  rw [hs] at hrep
  filter_upwards [hrep, Lp.coeFn_smul c (scalarMap W u)] with x hx hcx
  exact hx.symm.trans hcx

end PolynomialBase
end HotSpots.Barrel
