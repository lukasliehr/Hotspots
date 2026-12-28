import HotSpots.Spectrum.GroundState.LowestSubspaceSimplicity
import HotSpots.Spectrum.GroundState.FormNonnegativeGround
import HotSpots.Core.Interval.FormSimpleEigenspace

/-! Strictly positive and simple ground states of the constructed full
Neumann and mixed-cylinder forms. The Neumann assertion concerns index zero. -/

noncomputable section
set_option autoImplicit false
open MeasureTheory Set Filter

namespace HotSpots.WeightedSobolev

variable {d : ℕ} {K : Set (Space d)} (W : Weight K) (hd : 0 < d)
  (ho : IsOpen K) (hb : Bornology.IsBounded K) (hc : Convex ℝ K) (hn : K.Nonempty)

theorem neumann_ground_proportional (u v : graph W)
    (hu : Variational.IsEigenfunction (scalarMap W)
      (Variational.formValue (scalarMap W) (convexSpectrum W hd ho hb hc hn) 0) u)
    (hv : Variational.IsEigenfunction (scalarMap W)
      (Variational.formValue (scalarMap W) (convexSpectrum W hd ho hb hc hn) 0) v) :
    ∃ c : ℝ, v = c • u := by
  let : IsFiniteMeasure (volume.restrict K) := ⟨by simpa using hb.measure_lt_top (μ := volume)⟩
  rw [convexSpectrum_zero W hd ho hb hc hn] at hu hv
  obtain ⟨a, ha⟩ := zero_eigenfunction_smul_constant W ho hc.isPreconnected hu
  obtain ⟨b, hb'⟩ := zero_eigenfunction_smul_constant W ho hc.isPreconnected hv
  have ha0 : a ≠ 0 := by
    intro hz
    apply hu.1
    rw [ha, hz, zero_smul, map_zero]
  refine ⟨b / a, ?_⟩
  rw [ha, hb', smul_smul, div_mul_cancel₀ _ ha0]

theorem neumann_ground_positive_simple :
    ∃ h : graph W,
      Variational.IsEigenfunction (scalarMap W)
        (Variational.formValue (scalarMap W) (convexSpectrum W hd ho hb hc hn) 0) h ∧
      (∀ᵐ x ∂W.measure, 0 < scalarMap W h x) ∧
      ∀ v : graph W, Variational.IsEigenfunction (scalarMap W)
        (Variational.formValue (scalarMap W) (convexSpectrum W hd ho hb hc hn) 0) v →
        ∃ c : ℝ, v = c • h := by
  obtain ⟨h, hh, hp⟩ := exists_nonnegative_ground W hd ho hb hc hn
  exact ⟨h, hh, neumann_eigen_positive W ho hb hc hn hh hp,
    fun v hv => neumann_ground_proportional W hd ho hb hc hn h v hh hv⟩

theorem neumann_ground_finrank :
    Module.finrank ℝ (Variational.formEigenspace (scalarMap W)
      (Variational.formValue (scalarMap W) (convexSpectrum W hd ho hb hc hn) 0)) = 1 := by
  apply Variational.formEigenspace_finrank_eq_one (scalarMap W) (scalarMap_injective W ho)
    (scalarMap_isCompactOperator W ho hb hc) _ (neumann_ground_proportional W hd ho hb hc hn)
  exact ⟨_, Variational.formVector_eigen (scalarMap W) (convexSpectrum W hd ho hb hc hn) 0⟩

end HotSpots.WeightedSobolev

namespace HotSpots.Cylinder

open WeightedSobolev

variable {n : ℕ} {A : ℝ} {B : Set (Space n)} (hA : 0 < A) (ho : IsOpen B)
  (hb : Bornology.IsBounded B) (hc : Convex ℝ B) (hn : B.Nonempty) (W : Weight (domain A B))

theorem mixed_ground_proportional (u v : mixedSpace hA ho hb hc hn W)
    (hu : Variational.IsEigenfunction (V := mixedSpace hA ho hb hc hn W) (H := ScalarL2 W)
      (mixedInclusion hA ho hb hc hn W) (mixedValue hA ho hb hc hn W 0) u)
    (hv : Variational.IsEigenfunction (V := mixedSpace hA ho hb hc hn W) (H := ScalarL2 W)
      (mixedInclusion hA ho hb hc hn W) (mixedValue hA ho hb hc hn W 0) v) :
    ∃ c : ℝ, v = c • u := by
  apply lowest_eigen_proportional W (domain_open ho) (domain_bounded hb) (domain_convex hc)
    (domain_nonempty hA hn) (mixedSpace hA ho hb hc hn W)
    (mixedSpace_closed hA ho hb hc hn W) _ (negativePart_mem_mixedSpace hA ho hb hc hn W) _ u v hu hv
  · intro f G hf _ hs
    exact weak_supported_mem_mixedSpace hA ho hb hc hn W hf hs
  · exact Variational.energy_ge_ground (V := mixedSpace hA ho hb hc hn W) (H := ScalarL2 W)
      (mixedInclusion hA ho hb hc hn W) (mixedSpectrum hA ho hb hc hn W)
      (mixed_inclusion_injective hA ho hb hc hn W)

theorem mixed_ground_positive_simple :
    ∃ h : mixedSpace hA ho hb hc hn W,
      Variational.IsEigenfunction (V := mixedSpace hA ho hb hc hn W) (H := ScalarL2 W)
        (mixedInclusion hA ho hb hc hn W) (mixedValue hA ho hb hc hn W 0) h ∧
      (∀ᵐ x ∂W.measure, 0 < scalarMap W h.val x) ∧
      ∀ v : mixedSpace hA ho hb hc hn W,
        Variational.IsEigenfunction (V := mixedSpace hA ho hb hc hn W) (H := ScalarL2 W)
          (mixedInclusion hA ho hb hc hn W) (mixedValue hA ho hb hc hn W 0) v →
        ∃ c : ℝ, v = c • h := by
  apply Variational.exists_positive_simple (V := mixedSpace hA ho hb hc hn W)
    (mixedInclusion hA ho hb hc hn W) (mixedValue hA ho hb hc hn W 0)
  · intro u hu hp
    exact mixed_eigen_positive hA ho hb hc hn W hu hp
  · exact mixed_ground_proportional hA ho hb hc hn W
  · exact exists_nonnegative_mixed_ground hA ho hb hc hn W

theorem mixed_ground_finrank :
    Module.finrank ℝ (Variational.formEigenspace (V := mixedSpace hA ho hb hc hn W) (H := ScalarL2 W)
      (mixedInclusion hA ho hb hc hn W) (mixedValue hA ho hb hc hn W 0)) = 1 := by
  apply Variational.formEigenspace_finrank_eq_one (V := mixedSpace hA ho hb hc hn W) (H := ScalarL2 W)
    (mixedInclusion hA ho hb hc hn W) (mixed_inclusion_injective hA ho hb hc hn W)
    (mixed_inclusion_compact hA ho hb hc hn W) _ (mixed_ground_proportional hA ho hb hc hn W)
  exact ⟨_, mixedVector_eigen hA ho hb hc hn W 0⟩

end HotSpots.Cylinder
