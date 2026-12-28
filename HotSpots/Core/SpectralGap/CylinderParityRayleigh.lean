import HotSpots.Core.SpectralGap.CylinderParityMean
import HotSpots.Core.SpectralGap.CylinderParityHalfTests
import HotSpots.Sobolev.Cylinder.CylinderWeightedExtensionPairings
import HotSpots.Spectrum.Forms.CylinderMixedSpectrum

/-! Rayleigh lower bounds for the actual parity components. The even
bound uses the supplied half variance inequality; the odd bound uses the
constructed mixed spectrum and its attained lowest value. -/

noncomputable section
set_option autoImplicit false
open MeasureTheory Set Filter

namespace HotSpots.Cylinder

open WeightedSobolev

variable {n : ℕ} {A : ℝ} {B : Set (Space n)} (hA : 0 < A) (ho : IsOpen B)
  (hb : Bornology.IsBounded B) (hc : Convex ℝ B) (hn : B.Nonempty)
  (W : Weight (slab (-A) A B))
  (hsym : (fun z => W.density (reflection n z)) =ᵐ[volume.restrict (slab (-A) A B)] W.density)
  [IsFiniteMeasure (volume.restrict (slab (-A) A B))]
  [IsFiniteMeasure (volume.restrict (domain A B))]
  (hfull : volume.restrict (slab (-A) A B) ≠ 0)
  (hhalf : volume.restrict (domain A B) ≠ 0)

include hsym ho hb hc hn in
theorem normalizedEven_energy_lower {γ : ℝ}
    (hgap : ∀ v : graph ((positiveWeight hA W).normalize hhalf),
      γ * ‖FiniteMean.center ((positiveWeight hA W).normalize hhalf).measure
        (scalarMap ((positiveWeight hA W).normalize hhalf) v)‖ ^ 2 ≤
          energy ((positiveWeight hA W).normalize hhalf) v v)
    (u : graph (W.normalize hfull)) (hu : meanMap (W.normalize hfull) u = 0) :
    γ * ‖scalarMap (W.normalize hfull) (weightedEven (W.normalize hfull) (normalizedWeight_symmetry W hsym hfull) u)‖ ^ 2 ≤
      energy (W.normalize hfull) (weightedEven (W.normalize hfull) (normalizedWeight_symmetry W hsym hfull) u)
        (weightedEven (W.normalize hfull) (normalizedWeight_symmetry W hsym hfull) u) := by
  let P := weightedEven (W.normalize hfull) (normalizedWeight_symmetry W hsym hfull)
  let T := weightedEvenExtension hA ho hb hc hn ((positiveWeight hA W).normalize hhalf) (W.normalize hfull)
  let v := evenHalfTest (W.normalize hfull) (normalizedWeight_symmetry W hsym hfull)
    hA ho hb hc hn ((positiveWeight hA W).normalize hhalf) u
  have hv : T v = weightedEven (W.normalize hfull) (normalizedWeight_symmetry W hsym hfull) u :=
    evenHalfTest_extension (W.normalize hfull) (normalizedWeight_symmetry W hsym hfull)
      hA ho hb hc hn ((positiveWeight hA W).normalize hhalf) u
  have hm : meanMap ((positiveWeight hA W).normalize hhalf) v = 0 := by
    calc
      _ = meanMap (W.normalize hfull) (T v) := (normalizedEvenExtension_mean W hsym hA ho hb hc hn hfull hhalf v).symm
      _ = meanMap (W.normalize hfull) (P u) := congrArg (meanMap (W.normalize hfull)) hv
      _ = meanMap (W.normalize hfull) u := weightedEven_mean (W.normalize hfull) (normalizedWeight_symmetry W hsym hfull) u
      _ = 0 := hu
  calc
    _ = γ * ‖scalarMap (W.normalize hfull) (T v)‖ ^ 2 :=
      congrArg (fun z => γ * ‖scalarMap (W.normalize hfull) z‖ ^ 2) hv.symm
    _ = γ * ‖scalarMap ((positiveWeight hA W).normalize hhalf) v‖ ^ 2 :=
      congrArg (fun r : ℝ => γ * r) (normalizedEvenExtension_scalar_norm_sq hA ho hb hc hn W hsym hfull hhalf v)
    _ ≤ energy ((positiveWeight hA W).normalize hhalf) v v := by
      simpa only [center_scalar_of_mean_zero _ v hm] using hgap v
    _ = energy (W.normalize hfull) (T v) (T v) :=
      (normalizedEvenExtension_energy hA ho hb hc hn W hsym hfull hhalf v v).symm
    _ = _ := congrArg₂ (energy (W.normalize hfull)) hv hv

include hsym ho hb hc hn in
theorem normalizedOdd_energy_lower (u : graph (W.normalize hfull)) :
    mixedValue hA ho hb hc hn ((positiveWeight hA W).normalize hhalf) 0 *
      ‖scalarMap (W.normalize hfull) (weightedOdd (W.normalize hfull) (normalizedWeight_symmetry W hsym hfull) u)‖ ^ 2 ≤
        energy (W.normalize hfull) (weightedOdd (W.normalize hfull) (normalizedWeight_symmetry W hsym hfull) u)
          (weightedOdd (W.normalize hfull) (normalizedWeight_symmetry W hsym hfull) u) := by
  let lowest := mixedValue hA ho hb hc hn ((positiveWeight hA W).normalize hhalf) 0
  let T := weightedOddExtension hA ho hb hc hn ((positiveWeight hA W).normalize hhalf) (W.normalize hfull)
  let v := oddHalfTest (W.normalize hfull) (normalizedWeight_symmetry W hsym hfull)
    hA ho hb hc hn ((positiveWeight hA W).normalize hhalf) u
  have hv : T v = weightedOdd (W.normalize hfull) (normalizedWeight_symmetry W hsym hfull) u :=
    oddHalfTest_extension (W.normalize hfull) (normalizedWeight_symmetry W hsym hfull)
      hA ho hb hc hn ((positiveWeight hA W).normalize hhalf) u
  calc
    _ = lowest * ‖scalarMap (W.normalize hfull) (T v)‖ ^ 2 :=
      congrArg (fun z => lowest * ‖scalarMap (W.normalize hfull) z‖ ^ 2) hv.symm
    _ = lowest * ‖scalarMap ((positiveWeight hA W).normalize hhalf) v.val‖ ^ 2 :=
      congrArg (fun r : ℝ => lowest * r) (normalizedOddExtension_scalar_norm_sq hA ho hb hc hn W hsym hfull hhalf v)
    _ ≤ energy ((positiveWeight hA W).normalize hhalf) v.val v.val :=
      mixed_ground_lower_bound hA ho hb hc hn ((positiveWeight hA W).normalize hhalf) v
    _ = energy (W.normalize hfull) (T v) (T v) :=
      (normalizedOddExtension_energy hA ho hb hc hn W hsym hfull hhalf v v).symm
    _ = _ := congrArg₂ (energy (W.normalize hfull)) hv hv

include hsym ho hb hc hn in
theorem normalized_full_rayleigh_mixture {γ : ℝ}
    (hgap : ∀ v : graph ((positiveWeight hA W).normalize hhalf),
      γ * ‖FiniteMean.center ((positiveWeight hA W).normalize hhalf).measure
        (scalarMap ((positiveWeight hA W).normalize hhalf) v)‖ ^ 2 ≤ energy ((positiveWeight hA W).normalize hhalf) v v)
    (u : graph (W.normalize hfull)) (hu : meanMap (W.normalize hfull) u = 0) :
    γ * ‖scalarMap (W.normalize hfull) (weightedEven (W.normalize hfull) (normalizedWeight_symmetry W hsym hfull) u)‖ ^ 2 +
      mixedValue hA ho hb hc hn ((positiveWeight hA W).normalize hhalf) 0 *
        ‖scalarMap (W.normalize hfull) (weightedOdd (W.normalize hfull) (normalizedWeight_symmetry W hsym hfull) u)‖ ^ 2 ≤
          energy (W.normalize hfull) u u := by
  apply (add_le_add (normalizedEven_energy_lower hA ho hb hc hn W hsym hfull hhalf hgap u hu)
    (normalizedOdd_energy_lower hA ho hb hc hn W hsym hfull hhalf u)).trans_eq
  exact (weightedParity_energy_split (W.normalize hfull) (normalizedWeight_symmetry W hsym hfull) ho u).symm

end HotSpots.Cylinder
