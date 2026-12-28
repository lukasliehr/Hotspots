import HotSpots.Core.Normalization.CoreProductDensity
import HotSpots.Core.Normalization.DensityEnergyDefect
import HotSpots.Core.SpectralGap.CylinderMixedWeightChange

/-! Actual core eigenenergy transferred to the reference product measure. -/
noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 400000
open MeasureTheory Set Filter Metric
namespace HotSpots.CoreProduct
open WeightedSobolev
variable {n : ℕ} {A R : ℝ} (hA : 0 < A) (ε : ℝ) (hn : 0 < n) (hR : 0 < R)

theorem graph_energy_defect (W : Weight (Cylinder.domain A (ball (0 : Space n) R)))
    {a : Space n → ℝ} (haC : Continuous a) (ha : ∀ y ∈ ball (0 : Space n) R, 2 ≤ a y)
    (hw : (fun z => (W.density z : ℝ)) =ᵐ[volume.restrict (Cylinder.domain A (ball (0 : Space n) R))]
      ConditionalKernel.jointDensity ε a)
    (u : graph W) {ev base L : ℝ} (hL : 0 ≤ L) (hev : 0 ≤ ev) (hbase : base ≤ ev)
    (hu : energy W u u = ev * ‖scalarMap W u‖ ^ 2)
    (hscalar : ∀ᵐ z ∂W.measure, ‖scalarMap W u z‖ ≤ 1)
    (hgradient : ∀ᵐ z ∂W.measure, ‖gradientMap W u z‖ ≤ L) :
    let V := weight hA ε hn hR
    let v := changeWeight W V u
    energy V v v - base * ‖scalarMap V v‖ ^ 2 ≤
      L ^ 2 * V.measure.real {z | a (Cylinder.coordinate n z).2 ≠ 2} + (ev - base) := by
  let V := weight hA ε hn hR
  let v := changeWeight W V u
  let G : Space (n + 1) → ℝ := fun z => ‖gradientMap V v z‖ ^ 2
  let U : Space (n + 1) → ℝ := fun z => ‖scalarMap V v z‖ ^ 2
  let E := {z : Space (n + 1) | a (Cylinder.coordinate n z).2 ≠ 2}
  have hrepG : gradientMap V v =ᵐ[V.measure] gradientMap W u := changeWeight_gradient_ae W V u
  have hrepU : scalarMap V v =ᵐ[V.measure] scalarMap W u := changeWeight_scalar_ae W V u
  have hGb : ∀ᵐ z ∂V.measure, G z ∈ Icc 0 (L ^ 2) := by
    filter_upwards [hrepG, V.ae_iff.mpr (W.ae_iff.mp hgradient)] with z hz hb
    refine ⟨sq_nonneg _, ?_⟩
    change ‖gradientMap V v z‖ ^ 2 ≤ L ^ 2
    rw [hz]
    exact pow_le_pow_left₀ (norm_nonneg _) hb 2
  have hUb : ∀ᵐ z ∂V.measure, U z ∈ Icc 0 1 := by
    filter_upwards [hrepU, V.ae_iff.mpr (W.ae_iff.mp hscalar)] with z hz hb
    refine ⟨sq_nonneg _, ?_⟩
    change ‖scalarMap V v z‖ ^ 2 ≤ 1
    rw [hz]
    simpa using pow_le_pow_left₀ (norm_nonneg _) hb 2
  have hG : Integrable G V.measure := (Lp.memLp (gradientMap V v)).norm.integrable_sq
  have hU : Integrable U V.measure := (Lp.memLp (scalarMap V v)).norm.integrable_sq
  have hh : ∀ᵐ z ∂V.measure, ratio a z ∈ Icc 0 1 := by
    apply V.ae_iff.mpr
    filter_upwards [ae_restrict_mem (Cylinder.domain_open isOpen_ball).measurableSet] with z hz
    exact ratio_bounds ha hz
  have hratio : Continuous (ratio a) := by
    unfold ratio
    fun_prop
  have hmul {F : Space (n + 1) → ℝ} (hF : Integrable F V.measure) :
      Integrable (fun z => ratio a z * F z) V.measure := by
    apply hF.norm.mono' (hratio.aestronglyMeasurable.mul hF.aestronglyMeasurable)
    filter_upwards [hh] with z hz
    change ‖ratio a z * F z‖ ≤ ‖F z‖
    rw [norm_mul, Real.norm_eq_abs, abs_of_nonneg hz.1]
    exact (mul_le_mul_of_nonneg_right hz.2 (norm_nonneg _)).trans_eq (one_mul _)
  have hGE : (∫ z, G z ∂W.measure) = energy W u u := by
    calc
      _ = ∫ z, ‖gradientMap W u z‖ ^ 2 ∂W.measure := by
        apply integral_congr_ae
        filter_upwards [W.ae_iff.mpr (V.ae_iff.mp hrepG)] with z hz
        exact congrArg (fun x => ‖x‖ ^ 2) hz
      _ = ‖gradientMap W u‖ ^ 2 := (BoundedWeight.l2_norm_sq_integral _).symm
      _ = _ := (real_inner_self_eq_norm_sq (x := gradientMap W u)).symm
  have hUN : (∫ z, U z ∂W.measure) = ‖scalarMap W u‖ ^ 2 := by
    calc
      _ = ∫ z, ‖scalarMap W u z‖ ^ 2 ∂W.measure := by
        apply integral_congr_ae
        filter_upwards [W.ae_iff.mpr (V.ae_iff.mp hrepU)] with z hz
        exact congrArg (fun x => ‖x‖ ^ 2) hz
      _ = _ := (BoundedWeight.l2_norm_sq_integral _).symm
  have hweighted : (∫ z, ratio a z * G z ∂V.measure) =
      ev * ∫ z, ratio a z * U z ∂V.measure := by
    rw [weighted_integral hA ε hn hR W hw G, weighted_integral hA ε hn hR W hw U,
      hGE, hUN, hu]
    ring
  have hE : MeasurableSet E := (isClosed_singleton.preimage
    (haC.comp (Cylinder.coordinate n).continuous.snd)).isOpen_compl.measurableSet
  have hbound := DensityPerturbation.energy_defect_bound hE (sq_nonneg L) hev hbase hG hU
    (hmul hG) (hmul hU) hh hGb hUb (Eventually.of_forall (fun z hz => ratio_eq_one (by
      change ¬ a (Cylinder.coordinate n z).2 ≠ 2 at hz
      exact not_not.mp hz))) hweighted
  have hGU : (∫ z, G z ∂V.measure) = energy V v v := by
    exact (BoundedWeight.l2_norm_sq_integral _).symm.trans
      (real_inner_self_eq_norm_sq (x := gradientMap V v)).symm
  have hUU : (∫ z, U z ∂V.measure) = ‖scalarMap V v‖ ^ 2 :=
    (BoundedWeight.l2_norm_sq_integral _).symm
  rw [hGU, hUU] at hbound
  exact hbound

end HotSpots.CoreProduct
