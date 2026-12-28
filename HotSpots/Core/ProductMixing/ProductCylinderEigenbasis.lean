import HotSpots.Core.ProductMixing.CylinderProductL2Basis
import HotSpots.Core.ProductMixing.ProductCylinderEigenidentity
import HotSpots.Core.Interval.IntervalProbabilityWeight
import HotSpots.Core.Interval.IntervalHeatDecay
import HotSpots.Spectrum.Forms.ConvexNeumannSpectrum

/-! The complete product eigenbasis for the actual mixed cylinder form.
The interval factor is the normalized exponential--quadratic mixed form;
the transverse factor is the actual weighted Neumann form. -/

noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 3000000
open MeasureTheory Set Filter
open scoped Topology ContDiff NNReal

namespace HotSpots.ProductCylinderWeight

open WeightedSobolev RealLine

variable {n : ℕ} {A a ε : ℝ} {B : Set (Space n)}
  (hA : 0 < A) (ho : IsOpen B) (hb : Bornology.IsBounded B)
  (hc : Convex ℝ B) (hn : B.Nonempty) (hnDim : 0 < n)
  (WB : Weight B) [IsProbabilityMeasure WB.measure]

abbrev intervalWeight (a ε : ℝ) := IntervalPerturbation.probabilityWeight hA a ε

abbrev intervalRawWeight (a ε : ℝ) := IntervalPerturbation.boundedDensity hA a ε

def intervalScale (a ε : ℝ) : ℝ≥0 :=
  ((intervalRawWeight hA a ε).measure univ).toNNReal⁻¹

theorem intervalScale_pos (a ε : ℝ) : 0 < intervalScale hA a ε := by
  exact inv_pos.mpr (ENNReal.toNNReal_pos
    ((intervalRawWeight hA a ε).mass_ne_zero
      (IntervalPerturbation.domain_measure_ne_zero hA))
    (intervalRawWeight hA a ε).mass_lt_top.ne)

theorem intervalWeight_eq_scale (a ε : ℝ) :
    intervalWeight hA a ε =
      (Interval.continuousWeight hA (IntervalPerturbation.density a ε)
        (IntervalPerturbation.density_smooth a ε).continuous.continuousOn
        (fun t _ => IntervalPerturbation.density_pos a ε t)).scale
          (intervalScale hA a ε) (intervalScale_pos hA a ε) := by
  rfl

abbrev intervalBasis (a ε : ℝ) : HilbertBasis ℕ ℝ (ScalarL2 (intervalWeight hA a ε)) :=
  (Interval.mixedSpectrum hA (intervalWeight hA a ε)).basis

abbrev transverseSpectrum := WeightedSobolev.convexSpectrum WB hnDim ho hb hc hn

abbrev transverseBasis : HilbertBasis ℕ ℝ (ScalarL2 WB) :=
  (transverseSpectrum ho hb hc hn hnDim WB).basis

def intervalClassical (i : ℕ) : ClassicalFlux A
    (Interval.mixedValue hA (intervalWeight hA a ε) i)
    (IntervalPerturbation.density a ε)
    (scalarMap (intervalWeight hA a ε) (Interval.mixedVector hA (intervalWeight hA a ε) i).val ∘ RealLine.point)
    (RealLine.coordinate ∘ gradientMap
      (intervalWeight hA a ε) (Interval.mixedVector hA (intervalWeight hA a ε) i).val ∘ RealLine.point) :=
  Classical.choose (IntervalPerturbation.normalized_mixed_classical_regularity hA a ε
    (Interval.mixedVector hA (intervalWeight hA a ε) i)
    (Interval.mixedVector_eigen hA (intervalWeight hA a ε) i))

theorem intervalClassical_zero (i : ℕ) : (intervalClassical (a := a) (ε := ε) hA i).value 0 = 0 :=
  (Classical.choose_spec (IntervalPerturbation.normalized_mixed_classical_regularity hA a ε
    (Interval.mixedVector hA (intervalWeight hA a ε) i)
    (Interval.mixedVector_eigen hA (intervalWeight hA a ε) i))).1

theorem intervalClassical_end (i : ℕ) : (intervalClassical (a := a) (ε := ε) hA i).flux A = 0 :=
  (Classical.choose_spec (IntervalPerturbation.normalized_mixed_classical_regularity hA a ε
    (Interval.mixedVector hA (intervalWeight hA a ε) i)
    (Interval.mixedVector_eigen hA (intervalWeight hA a ε) i))).2

abbrev transverseVector (j : ℕ) : graph WB :=
  Variational.formVector (scalarMap WB) (transverseSpectrum ho hb hc hn hnDim WB) j

def productFormVector (hd : SmoothGraphDensity WB) (i j : ℕ) :
    Cylinder.mixedSpace hA ho hb hc hn (productWeight (intervalWeight hA a ε) WB) :=
  productMixedVector hA ho hb hc hn (intervalWeight hA a ε) WB
    (IntervalPerturbation.density_smooth a ε).continuous.continuousOn
    (fun t _ => IntervalPerturbation.density_pos a ε t)
    (intervalClassical (a := a) (ε := ε) hA i) hd (transverseVector ho hb hc hn hnDim WB j)
    (intervalClassical_zero (a := a) (ε := ε) hA i)

theorem intervalClassical_basis_ae (i : ℕ) :
    (fun x : Space 1 => (intervalClassical (a := a) (ε := ε) hA i).value (RealLine.coordinate x))
      =ᵐ[(intervalWeight hA a ε).measure] intervalBasis hA a ε i := by
  apply (intervalWeight hA a ε).ae_iff.mpr
  change ∀ᵐ x ∂volume.restrict (RealLine.coordinate ⁻¹' Ioo 0 A),
    (intervalClassical (a := a) (ε := ε) hA i).value (RealLine.coordinate x) =
      intervalBasis hA a ε i x
  have h := RealLine.ae_coordinate.mpr (intervalClassical (a := a) (ε := ε) hA i).value_ae
  have hbasis : scalarMap (intervalWeight hA a ε)
      (Interval.mixedVector hA (intervalWeight hA a ε) i).val = intervalBasis hA a ε i :=
    Interval.mixedVector_scalar hA (intervalWeight hA a ε) i
  filter_upwards [h] with x hx
  simpa only [Function.comp_apply, point_coordinate, hbasis] using hx

theorem productFormVector_scalar (hd : SmoothGraphDensity WB) (i j : ℕ) :
    Cylinder.mixedInclusion hA ho hb hc hn (productWeight (intervalWeight hA a ε) WB)
        (productFormVector hA ho hb hc hn hnDim WB hd i j) =
      productBasis (intervalWeight hA a ε) WB (intervalBasis hA a ε)
        (transverseBasis ho hb hc hn hnDim WB) (i, j) := by
  apply Lp.ext
  have hP := productMixedVector_scalar hA ho hb hc hn (intervalWeight hA a ε) WB
    (IntervalPerturbation.density_smooth a ε).continuous.continuousOn
    (fun t _ => IntervalPerturbation.density_pos a ε t)
    (intervalClassical (a := a) (ε := ε) hA i) hd (transverseVector ho hb hc hn hnDim WB j)
    (intervalClassical_zero (a := a) (ε := ε) hA i)
  change Cylinder.mixedInclusion hA ho hb hc hn (productWeight (intervalWeight hA a ε) WB)
      (productFormVector hA ho hb hc hn hnDim WB hd i j) =ᵐ[_] _ at hP
  have hB := productBasis_ae (intervalWeight hA a ε) WB (intervalBasis hA a ε)
    (transverseBasis ho hb hc hn hnDim WB) i j
  have hIprod : ∀ᵐ z ∂(intervalWeight hA a ε).measure.prod WB.measure,
      (intervalClassical (a := a) (ε := ε) hA i).value (RealLine.coordinate z.1) *
          scalarMap WB (transverseVector ho hb hc hn hnDim WB j) z.2 =
        intervalBasis hA a ε i z.1 * transverseBasis ho hb hc hn hnDim WB j z.2 := by
    filter_upwards [(Measure.quasiMeasurePreserving_fst
      (μ := (intervalWeight hA a ε).measure) (ν := WB.measure)).ae
        (intervalClassical_basis_ae (a := a) (ε := ε) hA i)] with z hz
    rw [hz, Variational.formVector_scalar]
  have hI := (coordinate_weighted (intervalWeight hA a ε) WB).quasiMeasurePreserving.ae hIprod
  filter_upwards [hP, hB, hI] with z hpz hbz hiz
  rw [hpz, hbz]
  change (intervalClassical (a := a) (ε := ε) hA i).value (Cylinder.axial n z) *
      scalarMap WB (transverseVector ho hb hc hn hnDim WB j) (Cylinder.transverse n z) =
    intervalBasis hA a ε i (coordinate n z).1 *
      transverseBasis ho hb hc hn hnDim WB j (coordinate n z).2 at hiz
  exact hiz

theorem productFormVector_eigen (hd : SmoothGraphDensity WB) (i j : ℕ) :
    Variational.IsEigenfunction
      (Cylinder.mixedInclusion hA ho hb hc hn (productWeight (intervalWeight hA a ε) WB))
      (Interval.mixedValue hA (intervalWeight hA a ε) i +
        Variational.formValue (scalarMap WB) (transverseSpectrum ho hb hc hn hnDim WB) j)
      (productFormVector hA ho hb hc hn hnDim WB hd i j) := by
  have hscalar := productFormVector_scalar (a := a) (ε := ε)
    hA ho hb hc hn hnDim WB hd i j
  have hne : Cylinder.mixedInclusion hA ho hb hc hn
      (productWeight (intervalWeight hA a ε) WB)
      (productFormVector hA ho hb hc hn hnDim WB hd i j) ≠ 0 := by
    rw [hscalar]
    exact (productBasis (intervalWeight hA a ε) WB (intervalBasis hA a ε)
      (transverseBasis ho hb hc hn hnDim WB)).orthonormal.ne_zero (i, j)
  exact productMixedVector_eigen hA ho hb hc hn (intervalWeight hA a ε) WB
    (IntervalPerturbation.density_smooth a ε).continuous.continuousOn
    (fun t _ => IntervalPerturbation.density_pos a ε t)
    (intervalScale hA a ε) (intervalScale_pos hA a ε)
    (intervalWeight_eq_scale hA a ε) (intervalClassical (a := a) (ε := ε) hA i)
    (intervalClassical_zero (a := a) (ε := ε) hA i)
    (intervalClassical_end (a := a) (ε := ε) hA i) hd
    (transverseVector ho hb hc hn hnDim WB j)
    (Variational.formVector_eigen (scalarMap WB)
      (transverseSpectrum ho hb hc hn hnDim WB) j) hne

end HotSpots.ProductCylinderWeight


