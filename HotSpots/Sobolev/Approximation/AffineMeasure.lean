import HotSpots.Sobolev.Approximation.ConvexInnerBuffer
import HotSpots.Sobolev.Approximation.SobolevConvergence

/-! Change of variables for the concrete homothety, including restricted L² data. -/

noncomputable section
set_option autoImplicit false
open MeasureTheory Set Metric Filter
open scoped Topology

namespace HotSpots.ConvexDomain

variable {d : ℕ}

def homothetyHomeomorph (a : Space d) {t : ℝ} (ht : t ≠ 0) : Space d ≃ₜ Space d where
  toFun := homothety a t
  invFun := homothety a t⁻¹
  left_inv := homothety_inverse a ht
  right_inv := by intro x; simpa using homothety_inverse a (inv_ne_zero ht) x
  continuous_toFun := homothety_continuous a t
  continuous_invFun := homothety_continuous a t⁻¹

def jacobian (d : ℕ) (t : ℝ) : ℝ := |(t ^ d)⁻¹|

theorem jacobian_nonneg (d : ℕ) (t : ℝ) : 0 ≤ jacobian d t := abs_nonneg _

theorem jacobian_pos {t : ℝ} (ht : t ≠ 0) : 0 < jacobian d t :=
  abs_pos.mpr (inv_ne_zero (pow_ne_zero _ ht))

theorem map_homothety (a : Space d) {t : ℝ} (ht : t ≠ 0) :
    Measure.map (homothety a t) volume = ENNReal.ofReal (jacobian d t) • volume := by
  have heq : homothety a t = (fun x : Space d => a + x) ∘
      ((fun x : Space d => t • x) ∘ (fun x : Space d => x - a)) := rfl
  have ha : Measurable (fun x : Space d => a + x) := measurable_const.add measurable_id
  have hb : Measurable (fun x : Space d => x - a) := measurable_id.sub measurable_const
  rw [heq, ← Measure.map_map ha ((measurable_const_smul t).comp hb),
    ← Measure.map_map (measurable_const_smul t) hb,
    (measurePreserving_sub_right volume a).map_eq, Measure.map_addHaar_smul volume ht,
    Measure.map_smul, (measurePreserving_add_left volume a).map_eq]
  simp [jacobian, Space]

theorem map_homothety_restrict (a : Space d) {t : ℝ} (ht : t ≠ 0) (K : Set (Space d)) :
    Measure.map (homothety a t) (volume.restrict (homothety a t ⁻¹' K)) =
      ENNReal.ofReal (jacobian d t) • volume.restrict K := by
  have he := (homothetyHomeomorph a ht).toMeasurableEquiv.restrict_map volume K
  change (Measure.map (homothety a t) volume).restrict K =
    Measure.map (homothety a t) (volume.restrict (homothety a t ⁻¹' K)) at he
  rw [← he]
  rw [map_homothety a ht, Measure.restrict_smul]

theorem homothety_quasiMeasurePreserving (a : Space d) {t : ℝ} (ht : t ≠ 0)
    (K : Set (Space d)) :
    Measure.QuasiMeasurePreserving (homothety a t)
      (volume.restrict (homothety a t ⁻¹' K)) (volume.restrict K) := by
  refine ⟨(homothety_continuous a t).measurable, ?_⟩
  rw [map_homothety_restrict a ht]
  exact Measure.smul_absolutelyContinuous

theorem integral_homothety_preimage {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (a : Space d) {t : ℝ} (ht : t ≠ 0) (K : Set (Space d)) (f : Space d → E) :
    ∫ x in homothety a t ⁻¹' K, f (homothety a t x) = jacobian d t • ∫ x in K, f x := by
  have he := integral_map_equiv (μ := volume.restrict (homothety a t ⁻¹' K))
    (homothetyHomeomorph a ht).toMeasurableEquiv f
  change (∫ x, f x ∂Measure.map (homothety a t) (volume.restrict (homothety a t ⁻¹' K))) =
    ∫ x in homothety a t ⁻¹' K, f (homothety a t x) at he
  rw [← he]
  rw [map_homothety_restrict a ht, integral_smul_measure,
    ENNReal.toReal_ofReal (jacobian_nonneg d t)]

theorem memLp_homothety_preimage {E : Type*} [NormedAddCommGroup E]
    (a : Space d) {t : ℝ} (ht : t ≠ 0) {K : Set (Space d)}
    {f : Space d → E} (hf : MemLp f 2 (volume.restrict K)) :
    MemLp (f ∘ homothety a t) 2 (volume.restrict (homothety a t ⁻¹' K)) := by
  apply MemLp.comp_of_map _ (homothety_continuous a t).measurable.aemeasurable
  rw [map_homothety_restrict a ht]
  exact hf.smul_measure ENNReal.ofReal_ne_top

theorem memLp_homothety {E : Type*} [NormedAddCommGroup E]
    (a : Space d) {t : ℝ} (ht : t ≠ 0) {K : Set (Space d)}
    (hpres : MapsTo (homothety a t) K K)
    {f : Space d → E} (hf : MemLp f 2 (volume.restrict K)) :
    MemLp (f ∘ homothety a t) 2 (volume.restrict K) :=
  (memLp_homothety_preimage a ht hf).mono_measure (Measure.restrict_mono_set volume hpres)

theorem integral_sq_homothety_le {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    (a : Space d) {t : ℝ} (ht : t ≠ 0) {K : Set (Space d)}
    (hpres : MapsTo (homothety a t) K K)
    {f : Space d → E} (hf : MemLp f 2 (volume.restrict K)) :
    (∫ x in K, ‖f (homothety a t x)‖ ^ 2) ≤ jacobian d t * ∫ x in K, ‖f x‖ ^ 2 := by
  have hcomp := memLp_homothety_preimage a ht hf
  calc
    _ ≤ ∫ x in homothety a t ⁻¹' K, ‖f (homothety a t x)‖ ^ 2 := by
      apply integral_mono_measure (Measure.restrict_mono_set volume hpres)
      · exact Eventually.of_forall fun x => sq_nonneg _
      · exact hcomp.norm.integrable_sq
    _ = _ := integral_homothety_preimage a ht K (fun x => ‖f x‖ ^ 2)

theorem homothety_congr_ae {E : Type*} (a : Space d) {t : ℝ} (ht : t ≠ 0)
    {K : Set (Space d)} (hpres : MapsTo (homothety a t) K K)
    {f g : Space d → E} (hfg : f =ᵐ[volume.restrict K] g) :
    f ∘ homothety a t =ᵐ[volume.restrict K] g ∘ homothety a t :=
  ((homothety_quasiMeasurePreserving a ht K).ae_eq hfg).filter_mono
    (ae_mono (Measure.restrict_mono_set volume hpres))

theorem norm_toLp_sq {α E : Type*} [MeasurableSpace α] {μ : Measure α}
    [NormedAddCommGroup E] [InnerProductSpace ℝ E] {f : α → E} (hf : MemLp f 2 μ) :
    ‖hf.toLp f‖ ^ 2 = ∫ x, ‖f x‖ ^ 2 ∂μ := by
  rw [BoundedWeight.l2_norm_sq_integral]
  exact integral_congr_ae (hf.coeFn_toLp.fun_comp (fun y => ‖y‖ ^ 2))

theorem norm_homothety_le {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    (a : Space d) {t : ℝ} (ht : t ≠ 0) {K : Set (Space d)}
    (hpres : MapsTo (homothety a t) K K)
    {f : Space d → E} (hf : MemLp f 2 (volume.restrict K)) :
    ‖(memLp_homothety a ht hpres hf).toLp (f ∘ homothety a t)‖ ≤
      Real.sqrt (jacobian d t) * ‖hf.toLp f‖ := by
  apply (sq_le_sq₀ (norm_nonneg _) (mul_nonneg (Real.sqrt_nonneg _) (norm_nonneg _))).mp
  rw [mul_pow, Real.sq_sqrt (jacobian_nonneg d t), norm_toLp_sq, norm_toLp_sq]
  exact integral_sq_homothety_le a ht hpres hf

theorem sqrt_jacobian {t : ℝ} (ht : 0 < t) :
    Real.sqrt (jacobian d t) = t ^ (-(d : ℝ) / 2) := by
  rw [jacobian, abs_of_pos (inv_pos.mpr (pow_pos ht _)), Real.sqrt_eq_rpow,
    ← Real.rpow_natCast, ← Real.rpow_neg_one, ← Real.rpow_mul ht.le,
    ← Real.rpow_mul ht.le]
  congr 1
  ring

end HotSpots.ConvexDomain
