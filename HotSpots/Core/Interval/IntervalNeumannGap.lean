import HotSpots.Core.Interval.IntervalQuadraticWeight
import HotSpots.Core.Interval.ConstantDriftNeumann
import HotSpots.Core.Interval.IntervalSpectralRealization

/-! A concrete uniform Neumann-gap lower bound for the actual perturbed
interval form, without fixing a weight-dependent mean-zero subspace. -/

noncomputable section
set_option autoImplicit false
open Set
open scoped ContDiff

namespace HotSpots.IntervalPerturbation

open RealLine WeightedSobolev

theorem linear_density (a : ℝ) : density a 0 = ConstantDrift.weight (a / 2) := by
  funext x
  unfold density ConstantDrift.weight
  congr 1
  ring

theorem linear_neumann_gap {A a : ℝ} (hA : 0 < A) (ha : 0 < a) :
    a ^ 2 / 4 + (Real.pi / A) ^ 2 ≤ neumannValue hA a 0 1 := by
  let W := boundedDensity hA a 0
  let s := HotSpots.Interval.neumannSpectrum hA W
  let u := Variational.formVector (scalarMap W) s 1
  have hu := Variational.formVector_eigen (scalarMap W) s 1
  have hμ : 0 < neumannValue hA a 0 1 := HotSpots.Interval.neumann_first_positive hA W
  have hw : ContDiffOn ℝ 1 (density a 0) (Icc 0 A) :=
    ((density_smooth a 0).of_le (by simp) : ContDiff ℝ 1 (density a 0)).contDiffOn
  obtain ⟨d, hd0, hdA⟩ := HotSpots.Interval.neumann_form_classical_regularity hA (density a 0) hw
    (fun t _ => density_pos a 0 t) u hu
  have H := ConstantDrift.positive_neumann_classification
    (f := scalarMap W u ∘ point) (g := coordinate ∘ gradientMap W u ∘ point)
    hA (div_pos ha (by norm_num : (0 : ℝ) < 2)) hμ
  rw [← linear_density a] at H
  obtain ⟨j, hj, hjval⟩ := H d (HotSpots.Interval.representative_nonzero W u hu.1 d.value_ae) hd0 hdA
  have hjR : (1 : ℝ) ≤ j := by exact_mod_cast (show 1 ≤ j by omega)
  have hq : Real.pi / A ≤ (j : ℝ) * Real.pi / A :=
    div_le_div_of_nonneg_right (by nlinarith [Real.pi_pos]) hA.le
  have hsq : (Real.pi / A) ^ 2 ≤ ((j : ℝ) * Real.pi / A) ^ 2 :=
    (sq_le_sq₀ (div_pos Real.pi_pos hA).le ((div_pos Real.pi_pos hA).le.trans hq)).mpr hq
  rw [hjval]
  nlinarith

theorem neumann_gap_lower_bound {A a ε : ℝ} (hA : 0 < A) (ha : 2 ≤ a) (hε : 0 ≤ ε) :
    Real.exp (-ε * A ^ 2) * (1 + Real.pi ^ 2 / A ^ 2) ≤ neumannValue hA a ε 1 := by
  have hlin := linear_neumann_gap hA (by linarith : 0 < a)
  have hbase : 1 + Real.pi ^ 2 / A ^ 2 ≤ neumannValue hA a 0 1 := by
    rw [div_pow] at hlin
    nlinarith
  exact (mul_le_mul_of_nonneg_left hbase (Real.exp_pos _).le).trans (neumannValue_compare hA a hε 1).1

end HotSpots.IntervalPerturbation
