import HotSpots.Core.Interval.IntervalBaselineRoot
import HotSpots.Core.Interval.ConstantDriftFlux
import HotSpots.Core.Interval.IntervalPositiveEigenvalue
import HotSpots.Core.Interval.IntervalSpectralRealization

/-! The explicit baseline is the actual normalized mixed ground solution.
The identification uses positivity and the all-H1 weak equations. -/

noncomputable section
set_option autoImplicit false
open MeasureTheory Set Filter
open scoped Topology ContDiff

namespace HotSpots.IntervalBaseline

open RealLine HotSpots.Interval

theorem length_pos : (0 : ℝ) < 4 := by norm_num

def density : ℝ → ℝ := ConstantDrift.weight 1

theorem density_smooth : ContDiffOn ℝ 1 density (Icc 0 4) :=
  ((ConstantDrift.weight_smooth 1).of_le (by simp) : ContDiff ℝ 1 density).contDiffOn

theorem density_pos (t : ℝ) (_ht : t ∈ Icc 0 4) : 0 < density t :=
  ConstantDrift.weight_pos 1 t

def boundedDensity : WeightedSobolev.Weight (domain 4) :=
  continuousWeight length_pos density density_smooth.continuousOn density_pos

def ground : NormalizedMixedSolution 4 (mixedValue length_pos boundedDensity 0) density :=
  normalizedMixedGround length_pos density density_smooth density_pos

theorem phi_weak : HasWeakDerivative (Ioo 0 4) phi (deriv phi) ∧ ZeroLeft 4 phi ∧
    MixedEquation 4 eigenvalue density phi (deriv phi) := by
  apply ConstantDrift.mixed_weak_of_global length_pos 1 phi
    (phi_smooth.of_le (by exact WithTop.coe_le_coe.mpr le_top)) _ phi_left phi_right_neumann
  intro t ht
  simpa only [mul_one] using phi_equation t

theorem ground_zeroLeft : ZeroLeft 4 ground.value :=
  ⟨ground.value, by
    apply ContDiffOn.absolutelyContinuousOnInterval
    simpa only [uIcc_of_le length_pos.le] using
      (ground.smooth.of_le (by norm_num) : ContDiffOn ℝ 1 ground.value (Icc 0 4)),
    EventuallyEq.rfl, ground.left_zero⟩

theorem mixedValue_eq : mixedValue length_pos boundedDensity 0 = eigenvalue := by
  apply (mixed_eigenvalues_eq_of_positive length_pos density_smooth.continuousOn
    (fun t ht => density_pos t (Ioo_subset_Icc_self ht))
    phi_weak.1 ground.weak_pair phi_weak.2.1 ground_zeroLeft phi_weak.2.2 ground.weak_equation
    phi_smooth.continuous.continuousOn ground.smooth.continuousOn
    (fun t ht => phi_positive ⟨ht.1, ht.2.le⟩)
    (fun t ht => ground.positive t ⟨ht.1, ht.2.le⟩)).symm

theorem ground_eq_phi : EqOn ground.value phi (Icc 0 4) := by
  let c := ConstantDrift.fluxOfGlobal 1 phi (phi_smooth.of_le (by exact WithTop.coe_le_coe.mpr le_top))
    (A := 4) (μ := eigenvalue) (fun t _ => by simpa only [mul_one] using phi_equation t)
  have hgEq : ∀ t ∈ Icc 0 4,
      HasDerivWithinAt (fun s => density s * derivWithin ground.value (Icc 0 4) s)
        (-eigenvalue * (density t * ground.value t)) (Icc 0 4) t := by
    intro t ht
    rw [← mixedValue_eq]
    exact ground.equation t ht
  let d := classicalFluxOfEquation length_pos density ground.value density_smooth density_pos
    ground.smooth hgEq
  obtain ⟨r, hr⟩ := c.proportional_mixed d density_smooth.continuousOn density_pos
    ⟨4, by norm_num, by change phi 4 ≠ 0; rw [phi_right]; norm_num⟩ phi_left ground.left_zero
  have hr1 : r = 1 := by
    have h := (hr 4 (by norm_num)).1
    change ground.value 4 = r * phi 4 at h
    rw [ground.normalized, phi_right, mul_one] at h
    exact h.symm
  intro t ht
  have h := (hr t ht).1
  change ground.value t = r * phi t at h
  simpa only [hr1, one_mul] using h

end HotSpots.IntervalBaseline
