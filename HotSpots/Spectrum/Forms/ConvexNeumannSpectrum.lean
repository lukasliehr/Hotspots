import HotSpots.Spectrum.Forms.ConstantMode
import HotSpots.Spectrum.Forms.WeightedEigenfunctionBridge

/-! # The constructed Neumann spectrum on a bounded open convex domain -/

noncomputable section
set_option autoImplicit false

open MeasureTheory Set

namespace HotSpots.Sobolev

variable {d : ℕ} {K : Set (Space d)}

def convexSpectrum (hd : 0 < d) (ho : IsOpen K) (hb : Bornology.IsBounded K)
    (hc : Convex ℝ K) (hn : K.Nonempty) :
    CompactSpectrum.OrderedData (Variational.resolvent (scalarMap K)) :=
  Variational.compactSpectrum (scalarMap K) (scalarMap_denseRange ho)
    (scalarMap_isCompactOperator ho hb hc) (scalarL2_not_finiteDimensional hd ho hb hn)

variable (hd : 0 < d) (ho : IsOpen K) (hb : Bornology.IsBounded K)
  (hc : Convex ℝ K) (hn : K.Nonempty)

theorem convexSpectrum_zero :
    Variational.formValue (scalarMap K) (convexSpectrum hd ho hb hc hn) 0 = 0 := by
  let : IsFiniteMeasure (volume.restrict K) := ⟨by simpa using hb.measure_lt_top (μ := volume)⟩
  exact Variational.value_zero_of_zero_eigenfunction _ _ (scalarMap_norm_le_one K)
    (constantOne_eigenfunction ho hn)

theorem convexSpectrum_first_positive :
    0 < Variational.formValue (scalarMap K) (convexSpectrum hd ho hb hc hn) 1 := by
  let : IsFiniteMeasure (volume.restrict K) := ⟨by simpa using hb.measure_lt_top (μ := volume)⟩
  exact Variational.first_positive_of_simple_zero _ _ (scalarMap_norm_le_one K)
    (constantOne_eigenfunction ho hn) (energy_zero_scalar_constant ho hc.isPreconnected)

theorem convexSpectrum_neumann (n : ℕ) :
    IsNeumannEigenfunction K
      (Variational.formValue (scalarMap K) (convexSpectrum hd ho hb hc hn) n)
      ((convexSpectrum hd ho hb hc hn).basis n) := by
  let s := convexSpectrum hd ho hb hc hn
  apply isNeumannEigenfunction_iff.mpr
  refine ⟨Variational.formVector (scalarMap K) s n, ?_, ?_⟩
  · exact (variational_eigenfunction_iff _ _).mp (Variational.formVector_eigen _ _ _)
  · rw [Variational.formVector_scalar]

theorem convexSpectrum_first_neumann :
    IsFirstNeumannEigenfunction K
      (Variational.formValue (scalarMap K) (convexSpectrum hd ho hb hc hn) 1)
      ((convexSpectrum hd ho hb hc hn).basis 1) := by
  let s := convexSpectrum hd ho hb hc hn
  refine ⟨convexSpectrum_first_positive hd ho hb hc hn, convexSpectrum_neumann hd ho hb hc hn 1, ?_⟩
  intro ν f hν hf
  obtain ⟨u, hu, _⟩ := isNeumannEigenfunction_iff.mp hf
  obtain ⟨n, hval⟩ := Variational.eigenvalue_index (scalarMap K) s
    ((variational_eigenfunction_iff ν u).mpr hu)
  have hn0 : n ≠ 0 := by
    intro h
    rw [h, convexSpectrum_zero hd ho hb hc hn] at hval
    exact hν.ne' hval.symm
  exact hval ▸ Variational.formValue_monotone (scalarMap K) s (by omega : 1 ≤ n)

theorem convexSpectrum_minmax (n : ℕ) :
    Variational.formValue (scalarMap K) (convexSpectrum hd ho hb hc hn) n =
      sInf ((fun W : Submodule ℝ (graph K) => sSup (Variational.rayleighValues (scalarMap K) W)) ''
        {W | Module.finrank ℝ W = n + 1}) :=
  Variational.minmax (scalarMap K) (scalarMap_injective ho) (convexSpectrum hd ho hb hc hn) n

end HotSpots.Sobolev

namespace HotSpots.WeightedSobolev

variable {d : ℕ} {K : Set (Space d)}

def convexSpectrum (w : Weight K) (hd : 0 < d) (ho : IsOpen K) (hb : Bornology.IsBounded K)
    (hc : Convex ℝ K) (hn : K.Nonempty) :
    CompactSpectrum.OrderedData (Variational.resolvent (scalarMap w)) :=
  Variational.compactSpectrum (scalarMap w) (scalarMap_denseRange w ho)
    (scalarMap_isCompactOperator w ho hb hc) (scalarL2_not_finiteDimensional w hd ho hb hn)

variable (w : Weight K) (hd : 0 < d) (ho : IsOpen K) (hb : Bornology.IsBounded K)
  (hc : Convex ℝ K) (hn : K.Nonempty)

theorem convexSpectrum_zero :
    Variational.formValue (scalarMap w) (convexSpectrum w hd ho hb hc hn) 0 = 0 := by
  let : IsFiniteMeasure (volume.restrict K) := ⟨by simpa using hb.measure_lt_top (μ := volume)⟩
  exact Variational.value_zero_of_zero_eigenfunction _ _ (scalarMap_norm_le_one w)
    (constantOne_eigenfunction w ho hn)

theorem convexSpectrum_first_positive :
    0 < Variational.formValue (scalarMap w) (convexSpectrum w hd ho hb hc hn) 1 := by
  let : IsFiniteMeasure (volume.restrict K) := ⟨by simpa using hb.measure_lt_top (μ := volume)⟩
  exact Variational.first_positive_of_simple_zero _ _ (scalarMap_norm_le_one w)
    (constantOne_eigenfunction w ho hn) (energy_zero_scalar_constant w ho hc.isPreconnected)

theorem convexSpectrum_neumann (n : ℕ) :
    Weighted.IsEigenfunction w
      (Variational.formValue (scalarMap w) (convexSpectrum w hd ho hb hc hn) n)
      ((convexSpectrum w hd ho hb hc hn).basis n) := by
  let s := convexSpectrum w hd ho hb hc hn
  apply (isEigenfunction_iff w).mpr
  refine ⟨Variational.formVector (scalarMap w) s n, Variational.formVector_eigen _ _ _, ?_⟩
  rw [Variational.formVector_scalar]

theorem convexSpectrum_first_le {ν : ℝ} {f : Space d → ℝ}
    (hν : 0 < ν) (hf : Weighted.IsEigenfunction w ν f) :
    Variational.formValue (scalarMap w) (convexSpectrum w hd ho hb hc hn) 1 ≤ ν := by
  let s := convexSpectrum w hd ho hb hc hn
  obtain ⟨u, hu, _⟩ := (isEigenfunction_iff w).mp hf
  obtain ⟨n, hval⟩ := Variational.eigenvalue_index (scalarMap w) s hu
  have hn0 : n ≠ 0 := by
    intro h
    rw [h, convexSpectrum_zero w hd ho hb hc hn] at hval
    exact hν.ne' hval.symm
  exact hval ▸ Variational.formValue_monotone (scalarMap w) s (by omega : 1 ≤ n)

theorem convexSpectrum_minmax (n : ℕ) :
    Variational.formValue (scalarMap w) (convexSpectrum w hd ho hb hc hn) n =
      sInf ((fun W : Submodule ℝ (graph w) => sSup (Variational.rayleighValues (scalarMap w) W)) ''
        {W | Module.finrank ℝ W = n + 1}) :=
  Variational.minmax (scalarMap w) (scalarMap_injective w ho) (convexSpectrum w hd ho hb hc hn) n

end HotSpots.WeightedSobolev
