import HotSpots.Core.Interval.CylinderOddL2Extension
import HotSpots.Core.SpectralGap.CylinderParityEigenfunctions
import HotSpots.Spectrum.Forms.CylinderMixedSpectrum
import HotSpots.Core.Interval.SpectralHeatIntertwining
import HotSpots.Heat.Semigroup.NeumannHeatOrder

/-! Odd extension intertwines the actual mixed and full Neumann heat. -/
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 400000
set_option backward.isDefEq.respectTransparency false
open MeasureTheory Set Filter
open scoped Topology NNReal
namespace HotSpots.Cylinder
open WeightedSobolev
variable {n : ℕ} {A : ℝ} {B : Set (Space n)} (hA : 0 < A) (ho : IsOpen B)
  (hb : Bornology.IsBounded B) (hc : Convex ℝ B) (hn : B.Nonempty)
  (W : Weight (slab (-A) A B))
  (hsym : (fun z => W.density (reflection n z)) =ᵐ[volume.restrict (slab (-A) A B)] W.density)

theorem mixedHeat_odd_extension (t : ℝ≥0) (f : ScalarL2 (positiveWeight hA W)) :
    oddL2Extension hA ho W hsym (mixedHeat hA ho hb hc hn (positiveWeight hA W) t f) =
      neumannHeat W (Nat.succ_pos n) (slab_open ho) (slab_bounded hb) (slab_convex hc)
        (slab_nonempty (by linarith) hn) t (oddL2Extension hA ho W hsym f) := by
  let V := positiveWeight hA W
  let N := neumannHeat W (Nat.succ_pos n) (slab_open ho) (slab_bounded hb) (slab_convex hc)
    (slab_nonempty (by linarith) hn) t
  have hvals (i : ℕ) : 0 ≤ mixedValue hA ho hb hc hn V i :=
    (mixed_ground_positive hA ho hb hc hn V).le.trans
      (mixedValue_monotone hA ho hb hc hn V (Nat.zero_le i))
  have heigen (i : ℕ) : N (oddL2Extension hA ho W hsym ((mixedSpectrum hA ho hb hc hn V).basis i)) =
      Spectral.heatFactor (mixedValue hA ho hb hc hn V i) t •
        oddL2Extension hA ho W hsym ((mixedSpectrum hA ho hb hc hn V).basis i) := by
    let u := mixedVector hA ho hb hc hn V i
    have he : oddL2Extension hA ho W hsym ((mixedSpectrum hA ho hb hc hn V).basis i) =
        scalarMap W (weightedOddExtension hA ho hb hc hn V W u) := by
      have hh := oddL2Extension_graph hA ho W hsym hb hc hn u
      change oddL2Extension hA ho W hsym (mixedInclusion hA ho hb hc hn V u) = _ at hh
      rw [mixedVector_scalar] at hh
      exact hh
    rw [he]
    have hu := (weightedOddExtension_eigen_iff hA ho hb hc hn W hsym u).mpr
      (mixedVector_eigen hA ho hb hc hn V i)
    exact Variational.heatOperator_eigenvector (scalarMap W)
      (convexSpectrum W (Nat.succ_pos n) (slab_open ho) (slab_bounded hb)
        (slab_convex hc) (slab_nonempty (by linarith) hn)) (scalarMap_norm_le_one W) t hu
  exact Spectral.heat_intertwining (mixedSpectrum hA ho hb hc hn V).basis
    (mixedValue hA ho hb hc hn V) hvals (oddL2Extension hA ho W hsym) N t heigen f

end HotSpots.Cylinder
