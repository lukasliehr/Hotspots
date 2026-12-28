import HotSpots.Core.Interval.IntervalSpectrum
import HotSpots.Core.Interval.IntervalAbsoluteForm
import HotSpots.Core.Interval.IntervalPositiveSolution

/-! The actual mixed ground eigenvalue has a strictly positive classical
eigenfunction, obtained by minimizing with the absolute-value graph element. -/

noncomputable section
set_option autoImplicit false
open MeasureTheory Set Filter
open scoped Topology ContDiff

namespace HotSpots.Interval

open RealLine WeightedSobolev

theorem mixed_eigen_of_equal_energy_norm {A : ℝ} (hA : 0 < A) (W : Weight (domain A))
    (μ : ℝ) (u v : mixedSpace hA W)
    (hu : Variational.IsEigenfunction (mixedInclusion hA W) μ u)
    (hmin : ∀ z : mixedSpace hA W, μ * ‖scalarMap W z.val‖ ^ 2 ≤ energy W z.val z.val)
    (he : energy W v.val v.val = energy W u.val u.val)
    (hn : ‖scalarMap W v.val‖ ^ 2 = ‖scalarMap W u.val‖ ^ 2) :
    Variational.IsEigenfunction (mixedInclusion hA W) μ v := by
  apply Variational.eigenfunction_of_equal_energy_norm (mixedInclusion hA W) μ u v hu
  · intro z
    change μ * ‖scalarMap W z.val‖ ^ 2 ≤
      Variational.energy (subspaceScalarMap W (mixedSpace hA W)) z z
    rw [subspace_variational_energy W (mixedSpace hA W) z z]
    exact hmin z
  · change Variational.energy (subspaceScalarMap W (mixedSpace hA W)) v v =
      Variational.energy (subspaceScalarMap W (mixedSpace hA W)) u u
    rw [subspace_variational_energy W (mixedSpace hA W) v v,
      subspace_variational_energy W (mixedSpace hA W) u u]
    exact he
  · exact hn

structure PositiveMixedGround {A : ℝ} (hA : 0 < A) (W : Weight (domain A)) (w : ℝ → ℝ) where
  vector : mixedSpace hA W
  eigen : Variational.IsEigenfunction (mixedInclusion hA W) (mixedValue hA W 0) vector
  classical : ClassicalFlux A (mixedValue hA W 0) w
    (scalarMap W vector.val ∘ point) (coordinate ∘ gradientMap W vector.val ∘ point)
  left_zero : classical.value 0 = 0
  right_flux_zero : classical.flux A = 0
  positive : ∀ t ∈ Ioc 0 A, 0 < classical.value t
  derivative_positive : ∀ t ∈ Ico 0 A, 0 < derivWithin classical.value (Icc 0 A) t

theorem exists_positive_mixed_ground {A : ℝ} (hA : 0 < A) (w : ℝ → ℝ)
    (hw : ContDiffOn ℝ 1 w (Icc 0 A)) (hp : ∀ t ∈ Icc 0 A, 0 < w t) :
    Nonempty (PositiveMixedGround hA (continuousWeight hA w hw.continuousOn hp) w) := by
  let W := continuousWeight hA w hw.continuousOn hp
  let u := mixedVector hA W 0
  have hu := mixedVector_eigen hA W 0
  obtain ⟨c, hc0, _hcA⟩ := mixed_form_classical_regularity hA w hw hp u hu
  obtain ⟨v, hv, hval, he, hn⟩ := exists_absolute_mixed_pair hA W w hw.continuousOn hp
    (continuousWeight_integral_ambient hA w hw.continuousOn hp) u.val c hc0
  let v0 : mixedSpace hA W := ⟨v, hv⟩
  have hv0 := mixed_eigen_of_equal_energy_norm hA W (mixedValue hA W 0) u v0 hu
    (mixed_ground_lower_bound hA W) he hn
  obtain ⟨d, hd0, hdA⟩ := mixed_form_classical_regularity hA w hw hp v0 hv0
  have hdabs : EqOn d.value (fun t => |c.value t|) (Icc 0 A) :=
    continuous_representative_unique hA d.value_contDiff.continuousOn c.value_contDiff.continuousOn.abs
      (d.value_ae.trans hval)
  have hdnonneg : ∀ t ∈ Icc 0 A, 0 ≤ d.value t := by
    intro t ht
    rw [hdabs ht]
    exact abs_nonneg _
  have hdpos := d.value_pos_of_nonneg hw.continuousOn hp
    (representative_nonzero W v0.val hv0.1 d.value_ae) hdnonneg hdA
  exact ⟨{
    vector := v0
    eigen := hv0
    classical := d
    left_zero := hd0
    right_flux_zero := hdA
    positive := hdpos
    derivative_positive :=
      d.derivative_pos_of_value_pos hA hw.continuousOn hp (mixed_ground_positive hA W) hdpos hdA }⟩

end HotSpots.Interval
