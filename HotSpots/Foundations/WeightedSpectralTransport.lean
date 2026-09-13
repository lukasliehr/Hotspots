import HotSpots.Foundations.WeightedEqualMeasure
import HotSpots.Foundations.WeightRelativeDensity
import HotSpots.Foundations.ConvexNeumannSpectrum
import HotSpots.Foundations.FormEigenspaces

/-! Equivalent actual weak eigenproblems preserve graph eigenspaces and the first positive eigenvalue. -/
noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1200000
open MeasureTheory Set Filter
namespace HotSpots.Weighted

theorem isEigenfunction_measure_eq {d : ℕ} {D : Set (Space d)}
    (W V : WeightedSobolev.Weight D) (he : W.measure = V.measure) (μ : ℝ) (f : Space d → ℝ) :
    IsEigenfunction W μ f ↔ IsEigenfunction V μ f := by
  unfold IsEigenfunction
  rw [he]

end HotSpots.Weighted
namespace HotSpots.WeightedSobolev
variable {d : ℕ} {D : Set (Space d)} (W V : Weight D) (ho : IsOpen D)
  (he : ∀ (μ : ℝ) (f : Space d → ℝ), Weighted.IsEigenfunction W μ f ↔ Weighted.IsEigenfunction V μ f)
include ho he

theorem formEigen_transport {μ : ℝ} {u : graph W} (hu : IsFormEigenfunction W μ u) :
    IsFormEigenfunction V μ (changeWeight W V u) := by
  have hraw : Weighted.IsEigenfunction V μ (scalarMap W u) :=
    (he μ (scalarMap W u)).mp ((isEigenfunction_iff W).mpr ⟨u, hu, EventuallyEq.rfl⟩)
  obtain ⟨v, hv, hrep⟩ := (isEigenfunction_iff V).mp hraw
  have hvu : v = changeWeight W V u := by
    apply scalarMap_injective V ho
    apply Lp.ext
    exact hrep.trans (changeWeight_scalar_ae W V u).symm
  exact hvu ▸ hv

theorem formEigen_transport_iff (μ : ℝ) (u : graph W) :
    IsFormEigenfunction V μ (changeWeight W V u) ↔ IsFormEigenfunction W μ u := by
  constructor
  · intro hu
    have hh := formEigen_transport V W ho (fun μ f => (he μ f).symm) hu
    rwa [changeWeight_inverse] at hh
  · exact formEigen_transport W V ho he

theorem mem_eigenspace_transport (μ : ℝ) (u : graph W) :
    changeWeight W V u ∈ Variational.formEigenspace (scalarMap V) μ ↔
      u ∈ Variational.formEigenspace (scalarMap W) μ := by
  by_cases hu : u = 0
  · subst u
    rw [map_zero]
    exact iff_of_true (Submodule.zero_mem _) (Submodule.zero_mem _)
  have hs : scalarMap W u ≠ 0 := by
    intro hz
    exact hu (scalarMap_injective W ho (hz.trans (map_zero _).symm))
  have ht : scalarMap V (changeWeight W V u) ≠ 0 := by
    intro hz
    have hzv := scalarMap_injective V ho (hz.trans (map_zero _).symm)
    exact hu ((changeWeight W V).injective (hzv.trans (map_zero _).symm))
  rw [Variational.mem_formEigenspace, Variational.mem_formEigenspace]
  constructor
  · intro h
    exact ((formEigen_transport_iff W V ho he μ u).mp ⟨ht, h⟩).2
  · intro h
    exact ((formEigen_transport_iff W V ho he μ u).mpr ⟨hs, h⟩).2

theorem eigenspace_map (μ : ℝ) :
    (Variational.formEigenspace (scalarMap W) μ).map (changeWeight W V).toLinearMap =
      Variational.formEigenspace (scalarMap V) μ := by
  ext v
  constructor
  · rintro ⟨u, hu, rfl⟩
    exact (mem_eigenspace_transport W V ho he μ u).mpr hu
  · intro hv
    refine ⟨changeWeight V W v, ?_, changeWeight_inverse V W v⟩
    exact (mem_eigenspace_transport V W ho (fun μ f => (he μ f).symm) μ v).mpr hv

def eigenspaceTransport (μ : ℝ) :
    Variational.formEigenspace (scalarMap W) μ ≃ₗ[ℝ] Variational.formEigenspace (scalarMap V) μ :=
  (changeWeight W V).toLinearEquiv.ofSubmodules _ _ (eigenspace_map W V ho he μ)

theorem eigenspace_finrank_transport (μ : ℝ) :
    Module.finrank ℝ (Variational.formEigenspace (scalarMap W) μ) =
      Module.finrank ℝ (Variational.formEigenspace (scalarMap V) μ) :=
  (eigenspaceTransport W V ho he μ).finrank_eq

theorem firstValue_transport (hd : 0 < d) (hb : Bornology.IsBounded D) (hc : Convex ℝ D) (hn : D.Nonempty) :
    Variational.formValue (scalarMap W) (convexSpectrum W hd ho hb hc hn) 1 =
      Variational.formValue (scalarMap V) (convexSpectrum V hd ho hb hc hn) 1 := by
  apply le_antisymm
  · exact convexSpectrum_first_le W hd ho hb hc hn (convexSpectrum_first_positive V hd ho hb hc hn)
      ((he _ _).mpr (convexSpectrum_neumann V hd ho hb hc hn 1))
  · exact convexSpectrum_first_le V hd ho hb hc hn (convexSpectrum_first_positive W hd ho hb hc hn)
      ((he _ _).mp (convexSpectrum_neumann W hd ho hb hc hn 1))

end HotSpots.WeightedSobolev
