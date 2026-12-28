import HotSpots.Heat.Ultracontractivity.NeumannEigenBound
import HotSpots.Sobolev.Compactness.ConvexLocalVolume
import HotSpots.Core.SpectralGap.WeightedEigenEnergy

/-! Essential boundedness for actual eigenfunctions without probability normalization. -/
noncomputable section
set_option autoImplicit false
open MeasureTheory Set Metric Filter
open scoped NNReal

namespace HotSpots.WeightedSobolev
variable {d : ℕ} {D : Set (Space d)} (W : Weight D)
  (hd : 0 < d) (ho : IsOpen D) (hb : Bornology.IsBounded D) (hc : Convex ℝ D) (hn : D.Nonempty)

include hd ho hb hc hn in
theorem actual_neumann_eigen_memLp_top {ν : ℝ} {u : graph W} (hu : IsFormEigenfunction W ν u) :
    MemLp (scalarMap W u) (⊤ : ENNReal) W.measure := by
  let : IsFiniteMeasure (volume.restrict D) := ⟨by simpa using hb.measure_lt_top (μ := volume)⟩
  have hD : volume.restrict D ≠ 0 := by
    intro hz
    have hmass : volume D = 0 := by
      simpa using congrArg (fun m : Measure (Space d) => m univ) hz
    exact (ho.measure_pos volume hn).ne' hmass
  have hw : Weighted.IsEigenfunction W ν (scalarMap W u) :=
    (isEigenfunction_iff W).mpr ⟨u, hu, Filter.EventuallyEq.rfl⟩
  have hnorm := (Weighted.isEigenfunction_normalize_iff W hD).mpr hw
  obtain ⟨v, hv, he⟩ := (isEigenfunction_iff (W.normalize hD)).mp hnorm
  obtain ⟨a, _, r, R, hr, hrR, hi, hout⟩ := ConvexDomain.exists_inner_outer_balls ho hb hn
  have hvm := neumann_eigen_memLp_top W hd hD ho hb hc hn hr hrR hi hout hv
  exact W.memLp_iff.mpr ((W.normalize hD).memLp_iff.mp (hvm.ae_eq he))

include ho hb hc in
theorem actual_neumann_zero_constant {u : graph W} (hu : IsFormEigenfunction W 0 u) :
    ∃ c : ℝ, scalarMap W u =ᵐ[W.measure] (fun _ => c) := by
  let : IsFiniteMeasure (volume.restrict D) := ⟨by simpa using hb.measure_lt_top (μ := volume)⟩
  apply (energy_eq_zero_iff_constant W ho hc.isPreconnected u).mp
  simpa only [zero_mul] using form_eigen_energy W hu

end HotSpots.WeightedSobolev
