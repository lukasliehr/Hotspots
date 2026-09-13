import HotSpots.Foundations.CylinderPositiveFiberFlux
import HotSpots.Foundations.CoreMixedReaction

/-! The linear axial function is a weak drift barrier, with positive reflecting flux. -/
noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 400000
open MeasureTheory Set Filter
open scoped ENNReal
namespace HotSpots.Cylinder
open WeightedSobolev
variable {n : ℕ} {A b ε : ℝ} {B : Set (Space n)} (hA : 0 < A) (ho : IsOpen B)
  (hb : Bornology.IsBounded B) (hc : Convex ℝ B) (hn : B.Nonempty)
  (W : Weight (domain A B))

def linearAxial : mixedSpace hA ho hb hc hn W :=
  axialTest hA ho hb hc hn W continuous_id.continuousOn continuous_const.continuousOn
    (fun x _ => hasDerivAt_id x) rfl

theorem linearAxial_scalar : scalarMap W (linearAxial hA ho hb hc hn W).val =ᵐ[W.measure] axial n :=
  axialTest_scalar hA ho hb hc hn W _ _ _ _

theorem linearAxial_gradient : gradientMap W (linearAxial hA ho hb hc hn W).val =ᵐ[W.measure]
    fun _ => axis n := by
  have hh := axialTest_gradient hA ho hb hc hn W
    continuous_id.continuousOn continuous_const.continuousOn (fun x _ => hasDerivAt_id x) rfl
  filter_upwards [hh] with z hz
  exact hz.trans (by simp only [axialGradient, one_smul])

theorem linearAxial_energy (v : graph W) : energy W (linearAxial hA ho hb hc hn W).val v =
    ∫ z, axial n (gradientMap W v z) ∂W.measure := by
  rw [energy_integral]
  apply integral_congr_ae
  filter_upwards [linearAxial_gradient hA ho hb hc hn W] with z hz
  rw [hz, ← real_inner_comm (axis n) (gradientMap W v z), inner_axis]

include ho hb in
theorem axial_drift_memLp {a : Space n → ℝ}
    (hm : AEMeasurable a (volume.restrict B)) (ha : ∀ y ∈ B, a y ∈ Icc 2 b) :
    MemLp (fun z => a (coordinate n z).2 + 2 * ε * axial n z) 2 W.measure := by
  letI : IsFiniteMeasure (volume.restrict (domain A B)) :=
    ⟨by simpa using (domain_bounded hb).measure_lt_top (μ := volume)⟩
  have ha' := (CoreMixed.coefficient_memLp ho hb W hm ha).mono_exponent (by simp : (2 : ℝ≥0∞) ≤ ∞)
  have hx : MemLp (axial n) 2 W.measure :=
    W.memLp_iff.mpr (axialLift_memLp ho hb continuous_id.continuousOn)
  have hh := (ha'.add (memLp_const (2 : ℝ))).add (hx.const_mul (2 * ε))
  convert hh using 1
  funext z
  simp only [Pi.add_apply]
  ring

theorem linearAxial_drift_lower {a : Space n → ℝ}
    (hm : AEMeasurable a (volume.restrict B)) (ha : ∀ y ∈ B, a y ∈ Icc 2 b)
    (hw : (fun z => (W.density z : ℝ)) =ᵐ[volume.restrict (domain A B)]
      ConditionalKernel.jointDensity ε a)
    (v : graph W) (hleft : weightedTrace hA ho hb hc hn W false v = 0)
    (hv : ∀ᵐ z ∂W.measure, 0 ≤ scalarMap W v z) :
    (∫ z, (a (coordinate n z).2 + 2 * ε * axial n z) * scalarMap W v z ∂W.measure) ≤
      energy W (linearAxial hA ho hb hc hn W).val v := by
  letI : IsFiniteMeasure (volume.restrict (domain A B)) :=
    ⟨by simpa using (domain_bounded hb).measure_lt_top (μ := volume)⟩
  have hG : Integrable (fun z => axial n (gradientMap W v z)) W.measure :=
    ((axial n).comp_memLp' (Lp.memLp (gradientMap W v))).integrable (by norm_num)
  have hR : Integrable (fun z => (a (coordinate n z).2 + 2 * ε * axial n z) * scalarMap W v z)
      W.measure := (axial_drift_memLp ho hb W hm ha).integrable_mul (Lp.memLp _)
  rw [linearAxial_energy, weighted_fubini W hw hG, weighted_fubini W hw hR]
  apply integral_mono_ae (weighted_fiber_integrable W hw hR).integral_prod_right
    (weighted_fiber_integrable W hw hG).integral_prod_right
  filter_upwards [nonnegative_fiber_flux hA ho hb hc hn W v
    hleft hv] with y hy
  have hac : AbsolutelyContinuousOnInterval (IntervalPerturbation.density (a y) ε) 0 A := by
    apply ContDiffOn.absolutelyContinuousOnInterval
    simpa only [uIcc_of_le hA.le] using
      ((IntervalPerturbation.density_smooth (a y) ε).of_le (by simp) :
        ContDiff ℝ 1 (IntervalPerturbation.density (a y) ε)).contDiffOn
  have hh := hy _ hac (IntervalPerturbation.density_pos (a y) ε A).le
  have he : -(∫ x in Ioo 0 A, scalarMap W v (point n (x, y)) *
      deriv (IntervalPerturbation.density (a y) ε) x) =
      ∫ x in Ioo 0 A, (a y + 2 * ε * x) * scalarMap W v (point n (x, y)) *
        IntervalPerturbation.density (a y) ε x := by
    rw [← integral_neg]
    apply integral_congr_ae
    exact Filter.Eventually.of_forall fun x => by
      dsimp only
      rw [(IntervalPerturbation.density_hasDerivAt (a y) ε x).deriv]
      ring
  rw [he] at hh
  have hg : 0 ≤ ConditionalKernel.gaussianFactor y := (Real.exp_pos _).le
  have hh' := mul_le_mul_of_nonneg_left hh hg
  rw [← integral_const_mul, ← integral_const_mul] at hh'
  convert hh' using 1 <;> apply integral_congr_ae <;>
    exact Filter.Eventually.of_forall fun x => by
      dsimp only
      simp only [ConditionalKernel.jointDensity, coordinate_point, axial_apply, point_head, smul_eq_mul]
      ring

end HotSpots.Cylinder
