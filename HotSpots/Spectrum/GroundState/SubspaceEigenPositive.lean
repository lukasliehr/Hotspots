import HotSpots.Spectrum.GroundState.InteriorPositiveAE
import HotSpots.Spectrum.GroundState.WeakSupportTrace
import HotSpots.Spectrum.Forms.WeightedEigenfunctionBridge

/-! Strict positivity instantiated on actual full and mixed weak form spaces. -/

noncomputable section
set_option autoImplicit false
open MeasureTheory Set Filter

namespace HotSpots.WeightedSobolev

variable {d : ℕ} {K : Set (Space d)}

theorem form_weak_pair_test (W : Weight K) (u : graph W) {ν : ℝ}
    {v : Space d → ℝ} {H : Space d → Space d} (hv : HasH1Gradient K v H)
    (he : energy W u (ofHasH1Gradient W hv) =
      ν * inner ℝ (scalarMap W u) (scalarMap W (ofHasH1Gradient W hv))) :
    (∫ x, inner ℝ (gradientMap W u x) (H x) ∂W.measure) =
      ν * ∫ x, scalarMap W u x * v x ∂W.measure := by
  rw [energy_integral, scalar_inner_integral] at he
  calc
    _ = ∫ x, inner ℝ (gradientMap W u x) (gradientMap W (ofHasH1Gradient W hv) x) ∂W.measure := by
      apply integral_congr_ae
      filter_upwards [gradient_ofHasH1Gradient W hv] with x hx
      rw [hx]
    _ = _ := he
    _ = _ := by
      congr 1
      apply integral_congr_ae
      filter_upwards [scalar_ofHasH1Gradient W hv] with x hx
      rw [hx]

theorem subspace_eigen_local_identity (W : Weight K) (S : Submodule ℝ (graph W))
    {ν : ℝ} {u : S}
    (hu : Variational.IsEigenfunction (V := S) (H := ScalarL2 W) (subspaceScalarMap W S) ν u)
    {v : Space d → ℝ} {H : Space d → Space d} (hv : HasH1Gradient K v H)
    (hm : ofHasH1Gradient W hv ∈ S) :
    (∫ x, inner ℝ (gradientMap W u.val x) (H x) ∂W.measure) =
      ν * ∫ x, scalarMap W u.val x * v x ∂W.measure := by
  let z : S := ⟨ofHasH1Gradient W hv, hm⟩
  apply form_weak_pair_test W u.val hv
  exact (subspace_variational_energy W S u z).symm.trans (hu.2 z)

theorem subspace_eigen_positive (W : Weight K) (ho : IsOpen K) (hb : Bornology.IsBounded K)
    (hc : Convex ℝ K) (hn : K.Nonempty) (S : Submodule ℝ (graph W))
    (hTest : ∀ (f : Space d → ℝ) (G : Space d → Space d) (hf : HasH1Gradient K f G),
      HasCompactSupport f → tsupport f ⊆ K → ofHasH1Gradient W hf ∈ S)
    {ν : ℝ} {u : S}
    (hu : Variational.IsEigenfunction (V := S) (H := ScalarL2 W) (subspaceScalarMap W S) ν u)
    (hp : ∀ᵐ x ∂W.measure, 0 ≤ scalarMap W u.val x) :
    ∀ᵐ x ∂W.measure, 0 < scalarMap W u.val x := by
  apply LogEnergy.positive_ae_of_weighted_integral_sq_pos W ho hb hc hn (hasH1Gradient W u.val) hp
    (hu.eigenvalue_nonneg (subspace_energy_nonneg W S u))
  · intro f G hf hcompact hs
    exact subspace_eigen_local_identity W S hu hf (hTest f G hf hcompact hs)
  · exact (scalar_square_pos_iff W _).mpr hu.1

theorem neumann_eigen_positive (W : Weight K) (ho : IsOpen K) (hb : Bornology.IsBounded K)
    (hc : Convex ℝ K) (hn : K.Nonempty) {ν : ℝ} {u : graph W}
    (hu : IsFormEigenfunction W ν u) (hp : ∀ᵐ x ∂W.measure, 0 ≤ scalarMap W u x) :
    ∀ᵐ x ∂W.measure, 0 < scalarMap W u x := by
  obtain ⟨hnorm, G, hG, he⟩ := (isEigenfunction_iff W).mpr ⟨u, hu, EventuallyEq.rfl⟩
  exact LogEnergy.positive_ae_of_weighted_integral_sq_pos W ho hb hc hn hG hp
    (form_eigenvalue_nonneg W hu) (fun f H hf _ _ => he f H hf) hnorm

end HotSpots.WeightedSobolev

namespace HotSpots.Cylinder

open WeightedSobolev

theorem mixed_eigen_positive {n : ℕ} {A : ℝ} {B : Set (Space n)} (hA : 0 < A) (ho : IsOpen B)
    (hb : Bornology.IsBounded B) (hc : Convex ℝ B) (hn : B.Nonempty) (W : Weight (domain A B))
    {ν : ℝ} {u : mixedSpace hA ho hb hc hn W}
    (hu : Variational.IsEigenfunction (V := mixedSpace hA ho hb hc hn W) (H := ScalarL2 W)
      (mixedInclusion hA ho hb hc hn W) ν u)
    (hp : ∀ᵐ x ∂W.measure, 0 ≤ scalarMap W u.val x) :
    ∀ᵐ x ∂W.measure, 0 < scalarMap W u.val x := by
  apply subspace_eigen_positive W (domain_open ho) (domain_bounded hb) (domain_convex hc)
    (domain_nonempty hA hn) (mixedSpace hA ho hb hc hn W) _ hu hp
  intro f G hf _ hs
  exact weak_supported_mem_mixedSpace hA ho hb hc hn W hf hs

end HotSpots.Cylinder
