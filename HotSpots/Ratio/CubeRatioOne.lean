import HotSpots.Ratio.CubeVariance
import HotSpots.Barrel.HeatLift.ProductCylinderGreenAssembly
import HotSpots.Spectrum.Forms.EigenfunctionIdentities
import HotSpots.Ratio.EigenfunctionBoundaryRepresentatives
import HotSpots.Barrel.OuterTrace.BarrelRadialFunction

noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 1000000
open MeasureTheory Set Filter
open scoped Topology ContDiff NNReal ENNReal

namespace HotSpots.Cube

open ProbabilityVariance ProductCylinder Barrel

def fiberCosine (d : ℕ) : Space (d + 1) → ℝ :=
  Barrel.fiberFunction (k := d) (fun w : Space 1 =>
    Real.cos (Real.pi * RealLine.coordinate w))

theorem fiberCosine_contDiff (d : ℕ) : ContDiff ℝ ∞ (fiberCosine d) := by
  apply Barrel.fiberFunction_contDiff
  fun_prop

theorem interval_cosine_data :
    (0 < ∫ w in Interval.domain 1,
      Real.cos (Real.pi * RealLine.coordinate w) ^ 2) ∧
    ∃ g : Space 1 → Space 1,
      HasH1Gradient (Interval.domain 1)
        (fun w => Real.cos (Real.pi * RealLine.coordinate w)) g ∧
      ∀ (v : Space 1 → ℝ) (Dv : Space 1 → Space 1),
        HasH1Gradient (Interval.domain 1) v Dv →
        (∫ w in Interval.domain 1, inner ℝ (g w) (Dv w)) =
          Real.pi ^ 2 * (∫ w in Interval.domain 1,
            Real.cos (Real.pi * RealLine.coordinate w) * v w) := by
  have h := Interval.cosine_weak_eigenfunction (A := 1) zero_lt_one
  unfold Weighted.IsEigenfunction at h
  rw [interval_oneWeight_measure] at h
  simpa only [div_one] using h

theorem fiberCosine_neumann (d : ℕ) :
    IsNeumannEigenfunction (domain (d + 1)) (Real.pi ^ 2) (fiberCosine d) := by
  let b : Space 1 → ℝ := fun w => Real.cos (Real.pi * RealLine.coordinate w)
  let U := ProductCylinder.domain (domain d) (Interval.domain 1)
  have hb : ContDiff ℝ ∞ b := by
    dsimp only [b]
    fun_prop
  have hU : HasH1Gradient U (fiberCosine d) (gradient (fiberCosine d)) := by
    apply bounded_contDiff_hasH1Gradient
      (ProductCylinder.domain_open (domain_open d) (Interval.domain_open 1))
      (ProductCylinder.domain_bounded (domain_bounded d) (Interval.domain_bounded 1))
    exact (fiberCosine_contDiff d).of_le (by simp)
  obtain ⟨hposI, g, hg, hweakI⟩ := interval_cosine_data
  have hbg : HasH1Gradient (Interval.domain 1) b (gradient b) := by
    apply bounded_contDiff_hasH1Gradient (Interval.domain_open 1) (Interval.domain_bounded 1)
    exact hb.of_le (by simp)
  have hgeq : g =ᵐ[volume.restrict (Interval.domain 1)] gradient b := by
    exact hg.unique (by simpa only [b] using hbg) (Interval.domain_open 1)
  have hpos : 0 < ∫ z in U, fiberCosine d z ^ 2 := by
    have hi : Integrable (fun z => fiberCosine d z ^ 2) (volume.restrict U) :=
      hU.1.integrable_sq
    rw [ProductCylinder.integral_fiber hi]
    simpa [U, fiberCosine, Barrel.fiberFunction, Barrel.fiberMap_apply,
      ProductCylinder.point, volume_one] using hposI
  rw [domain_succ]
  refine ⟨hpos, gradient (fiberCosine d), hU, ?_⟩
  intro v Dv hv
  have hsections := ProductCylinder.weak_pair_fiber_sections (boundedConvexDomain d)
    ⟨Interval.domain_nonempty zero_lt_one, Interval.domain_open 1,
      Interval.domain_bounded 1, Interval.domain_convex 1⟩ hv
  have hleft : Integrable (fun z => inner ℝ (gradient (fiberCosine d) z) (Dv z))
      (volume.restrict U) := L2Raw.integrable_inner hU.2.1 hv.2.1
  have hright : Integrable (fun z => fiberCosine d z * v z)
      (volume.restrict U) := hU.1.integrable_mul hv.1
  rw [ProductCylinder.integral_fiber hleft, ProductCylinder.integral_fiber hright]
  rw [← integral_const_mul]
  apply integral_congr_ae
  filter_upwards [hsections] with x hx
  have hi := hweakI (fun w => v (ProductCylinder.point d 1 (x,w)))
    (fun w => Barrel.fiberMap d 1 (Dv (ProductCylinder.point d 1 (x,w)))) hx
  have hi' :
      (∫ w in Interval.domain 1, inner ℝ (gradient b w)
        (Barrel.fiberMap d 1 (Dv (ProductCylinder.point d 1 (x,w))))) =
        Real.pi ^ 2 * (∫ w in Interval.domain 1,
          b w * v (ProductCylinder.point d 1 (x,w))) := by
    calc
      _ = ∫ w in Interval.domain 1, inner ℝ (g w)
          (Barrel.fiberMap d 1 (Dv (ProductCylinder.point d 1 (x,w)))) := by
        apply integral_congr_ae
        filter_upwards [hgeq] with w hw
        rw [hw]
      _ = _ := by simpa only [b] using hi
  have hgrad (z : Space (d + 1)) :
      gradient (fiberCosine d) z =
        Barrel.fiberInclusion d 1 (gradient b (Barrel.fiberMap d 1 z)) := by
    exact Barrel.fiberFunction_gradient (hb.differentiable (by simp)) z
  calc
    (∫ w in Interval.domain 1,
        inner ℝ (gradient (fiberCosine d) (ProductCylinder.point d 1 (x,w)))
          (Dv (ProductCylinder.point d 1 (x,w)))) =
        ∫ w in Interval.domain 1, inner ℝ (gradient b w)
          (Barrel.fiberMap d 1 (Dv (ProductCylinder.point d 1 (x,w)))) := by
      apply integral_congr_ae
      filter_upwards with w
      rw [hgrad, Barrel.fiberInclusion_inner]
      simp only [Barrel.fiberMap_apply, ProductCylinder.point,
        ContinuousLinearEquiv.apply_symm_apply]
    _ = Real.pi ^ 2 * (∫ w in Interval.domain 1,
          b w * v (ProductCylinder.point d 1 (x,w))) := hi'
    _ = Real.pi ^ 2 * (∫ w in Interval.domain 1,
          fiberCosine d (ProductCylinder.point d 1 (x,w)) *
            v (ProductCylinder.point d 1 (x,w))) := by
      congr 1
      apply integral_congr_ae
      filter_upwards with w
      simp only [fiberCosine, Barrel.fiberFunction, Barrel.fiberMap_apply,
        ProductCylinder.point, ContinuousLinearEquiv.apply_symm_apply, b]

theorem fiberCosine_first (d : ℕ) :
    IsFirstNeumannEigenfunction (domain (d + 1)) (Real.pi ^ 2) (fiberCosine d) := by
  refine ⟨sq_pos_of_pos Real.pi_pos, fiberCosine_neumann d, ?_⟩
  intro μ v hμ hv
  have hmean : (∫ x in domain (d + 1), v x) = 0 :=
    IsNeumannEigenfunction.integral_eq_zero hv hμ.ne'
  obtain ⟨hpos, Dv, hvgrad, hweak⟩ := hv
  have hb := sharp_variance (d := d + 1) (by omega) hvgrad
  rw [hmean] at hb
  simp only [sub_zero, sq_abs] at hb
  have henergy : (∫ x in domain (d + 1), ‖Dv x‖ ^ 2) =
      μ * (∫ x in domain (d + 1), v x ^ 2) := by
    calc
      _ = ∫ x in domain (d + 1), inner ℝ (Dv x) (Dv x) := by
        apply integral_congr_ae
        filter_upwards with x
        exact (real_inner_self_eq_norm_sq (Dv x)).symm
      _ = μ * (∫ x in domain (d + 1), v x * v x) := hweak v Dv hvgrad
      _ = _ := by congr 1; apply integral_congr_ae; filter_upwards with x; ring
  rw [henergy] at hb
  let A : ℝ := ∫ x in domain (d + 1), v x ^ 2
  have hA : 0 < A := by exact hpos
  have hpi : 0 < Real.pi ^ 2 := sq_pos_of_pos Real.pi_pos
  have hb' : A ≤ μ * A / (Real.pi ^ 2) := by
    have heq : varianceConstant * (μ * A) = μ * A / (Real.pi ^ 2) := by
      unfold varianceConstant
      rw [div_eq_mul_inv]
      ring
    simpa only [A, heq] using hb
  have hmul := (le_div_iff₀ hpi).mp hb'
  nlinarith

theorem exists_frontier_fiberCosine_one (d : ℕ) :
    ∃ z ∈ frontier (domain (d + 1)), fiberCosine d z = 1 := by
  obtain ⟨x, hx⟩ := domain_nonempty d
  let w₀ : Space 1 := RealLine.point 0
  have hw : w₀ ∈ frontier (Interval.domain 1) := by
    have ht : w₀ ∈ RealLine.coordinate.toHomeomorph ⁻¹'
        frontier (Ioo (0 : ℝ) 1) := by
      change RealLine.coordinate w₀ ∈ frontier (Ioo (0 : ℝ) 1)
      rw [frontier_Ioo zero_lt_one]
      simp [w₀]
    rw [RealLine.coordinate.toHomeomorph.preimage_frontier] at ht
    change w₀ ∈ frontier (RealLine.coordinate.toHomeomorph ⁻¹' Ioo (0 : ℝ) 1)
    exact ht
  have hp : (x, w₀) ∈ frontier (domain d ×ˢ Interval.domain 1) := by
    rw [frontier_prod_eq]
    exact Or.inl ⟨subset_closure hx, hw⟩
  let z := ProductCylinder.point d 1 (x,w₀)
  have hz : z ∈ frontier (ProductCylinder.domain (domain d) (Interval.domain 1)) := by
    have ht : z ∈ (Barrel.coordinates d 1).toHomeomorph ⁻¹'
        frontier (domain d ×ˢ Interval.domain 1) := by
      change Barrel.coordinates d 1 z ∈ frontier (domain d ×ˢ Interval.domain 1)
      simpa only [z, ProductCylinder.point, ContinuousLinearEquiv.apply_symm_apply] using hp
    rw [(Barrel.coordinates d 1).toHomeomorph.preimage_frontier] at ht
    change z ∈ frontier ((Barrel.coordinates d 1).toHomeomorph ⁻¹'
      (domain d ×ˢ Interval.domain 1))
    exact ht
  refine ⟨z, ?_, ?_⟩
  · simpa only [domain_succ] using hz
  · simp [z, w₀, fiberCosine, Barrel.fiberFunction, Barrel.fiberMap_apply]

theorem fiberCosine_maxOn_closure (d : ℕ) :
    maxOn (closure (domain (d + 1))) (fiberCosine d) = 1 := by
  unfold maxOn
  apply IsGreatest.csSup_eq
  constructor
  · obtain ⟨z, hz, hu⟩ := exists_frontier_fiberCosine_one d
    exact ⟨z, frontier_subset_closure hz, hu⟩
  · rintro y ⟨z, _hz, rfl⟩
    exact Real.cos_le_one _

theorem fiberCosine_maxOn_frontier (d : ℕ) :
    maxOn (frontier (domain (d + 1))) (fiberCosine d) = 1 := by
  unfold maxOn
  apply IsGreatest.csSup_eq
  constructor
  · obtain ⟨z, hz, hu⟩ := exists_frontier_fiberCosine_one d
    exact ⟨z, hz, hu⟩
  · rintro y ⟨z, _hz, rfl⟩
    exact Real.cos_le_one _

theorem fiberCosine_HS (d : ℕ) : HS (domain (d + 1)) (fiberCosine d) = 1 := by
  rw [HS, fiberCosine_maxOn_closure, fiberCosine_maxOn_frontier]
  norm_num

/-- The unit cube contributes the exact signed hot-spots ratio one in every
positive dimension. -/
theorem ratio_one_mem (d : ℕ) : 1 ∈ convexHotSpotsRatios (d + 1) := by
  refine ⟨domain (d + 1), Real.pi ^ 2, fiberCosine d,
    boundedConvexDomain (d + 1), fiberCosine_first d, ?_, ?_⟩
  · exact (fiberCosine_contDiff d).continuous.continuousOn
  · exact (fiberCosine_HS d).symm

end HotSpots.Cube
