import HotSpots.Spectrum.Forms.ConvexNeumannSpectrum
import HotSpots.Spectrum.Forms.FormEigenspaces
import HotSpots.Spectrum.Forms.MixedResolvent

/-!
# Compact spectra on actual closed form subspaces

Later boundary-trace constructions supply the closed subspace and prove
containment of compact tests. The exclusion of nonzero constant pairs gives
strict positivity of the constructed ground eigenvalue.
-/

noncomputable section
set_option autoImplicit false

open MeasureTheory Set

namespace HotSpots.Variational

variable {V H : Type*}
  [NormedAddCommGroup V] [InnerProductSpace ℝ V]
  [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]

def subspaceSpectrum (J : V →L[ℝ] H) (S : Submodule ℝ V) [CompleteSpace S]
    (hd : DenseRange (J.comp S.subtypeL)) (hc : IsCompactOperator J)
    (hH : ¬ FiniteDimensional ℝ H) :
    CompactSpectrum.OrderedData (resolvent (J.comp S.subtypeL)) :=
  compactSpectrum (J.comp S.subtypeL) hd (hc.comp_clm S.subtypeL) hH

end HotSpots.Variational

namespace HotSpots.WeightedSobolev

variable {d : ℕ} {K : Set (Space d)}

theorem subspaceScalarMap_isCompactOperator (w : Weight K) (S : Submodule ℝ (graph w))
    (ho : IsOpen K) (hb : Bornology.IsBounded K) (hc : Convex ℝ K) :
    IsCompactOperator (subspaceScalarMap w S) :=
  (scalarMap_isCompactOperator w ho hb hc).comp_clm S.subtypeL

/-- Supplies the zero-exclusion hypothesis of the generic ground-positivity theorem. -/
theorem subspace_zero_excluded (w : Weight K) (S : Submodule ℝ (graph w))
    [IsFiniteMeasure (volume.restrict K)] (ho : IsOpen K) (hc : IsPreconnected K)
    (hNoConst : ∀ u : S, (∃ c : ℝ, scalarMap w u.val =ᵐ[w.measure] (fun _ => c)) → u = 0)
    (u : S) (hu : Variational.energy (subspaceScalarMap w S) u u = 0) :
    subspaceScalarMap w S u = 0 := by
  rw [subspace_variational_energy] at hu
  have hu0 := hNoConst u ((energy_eq_zero_iff_constant w ho hc u.val).mp hu)
  rw [hu0, map_zero]

end HotSpots.WeightedSobolev
