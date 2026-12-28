import HotSpots.Sobolev.Calculus.SobolevLimit
import HotSpots.Sobolev.Approximation.DomainMollification

/-! Smooth pullback, bounded operator fields, and exact restricted-volume
transport used to pass the interior mollification identities to the limit. -/
noncomputable section
set_option autoImplicit false
open MeasureTheory Set Filter
open scoped Topology ContDiff

namespace HotSpots.VolumePullback
variable {d : ℕ} {O : Set (Space d)}

theorem preserving_restrict (T : Space d ≃ₜ Space d) (hT : MeasurePreserving T volume volume)
    (O : Set (Space d)) : MeasurePreserving T (volume.restrict (T ⁻¹' O)) (volume.restrict O) := by
  refine ⟨T.continuous.measurable, ?_⟩
  have he := T.toMeasurableEquiv.restrict_map volume O
  change (Measure.map T volume).restrict O = Measure.map T (volume.restrict (T ⁻¹' O)) at he
  rw [← he, hT.map_eq]

def field (T : Space d → Space d) (x : Space d) : Space d →L[ℝ] Space d :=
  (fderiv ℝ T x).adjoint

theorem field_continuous {T : Space d → Space d} (hT : ContDiff ℝ ∞ T) : Continuous (field T) :=
  ContinuousLinearMap.adjoint.continuous.comp (hT.continuous_fderiv (by simp))

theorem field_norm (T : Space d → Space d) (x : Space d) : ‖field T x‖ = ‖fderiv ℝ T x‖ :=
  ContinuousLinearMap.adjoint.norm_map _

theorem gradient_comp {T : Space d → Space d} {f : Space d → ℝ}
    (hT : Differentiable ℝ T) (hf : Differentiable ℝ f) (x : Space d) :
    gradient (f ∘ T) x = field T x (gradient f (T x)) := by
  apply ext_inner_right ℝ
  intro v
  rw [field, inner_gradient_left, ContinuousLinearMap.adjoint_inner_left, inner_gradient_left,
    fderiv_comp x (hf (T x)) (hT x)]
  rfl

theorem operator_memLp {A : Space d → Space d →L[ℝ] Space d}
    (hA : Continuous A) {G : Space d → Space d} (hG : MemLp G 2 (volume.restrict O))
    {C : ℝ} (hb : ∀ᵐ x ∂volume.restrict O, ‖A x‖ ≤ C) :
    MemLp (fun x => A x (G x)) 2 (volume.restrict O) := by
  apply hG.of_le_mul (c := C)
    ((continuous_fst.clm_apply continuous_snd).comp_aestronglyMeasurable
      (hA.aestronglyMeasurable.prodMk hG.1))
  filter_upwards [hb] with x hx
  exact (A x).le_opNorm (G x) |>.trans (mul_le_mul_of_nonneg_right hx (norm_nonneg _))

theorem operator_error_le {A : Space d → Space d →L[ℝ] Space d}
    (hA : Continuous A) {G H : Space d → Space d}
    (hG : MemLp G 2 (volume.restrict O)) (hH : MemLp H 2 (volume.restrict O))
    {C : ℝ} (hC : 0 ≤ C) (hb : ∀ᵐ x ∂volume.restrict O, ‖A x‖ ≤ C) :
    (∫ x in O, ‖A x (G x) - A x (H x)‖ ^ 2) ≤ C ^ 2 * ∫ x in O, ‖G x - H x‖ ^ 2 := by
  rw [← integral_const_mul]
  apply integral_mono_ae
    (((operator_memLp hA hG hb).sub (operator_memLp hA hH hb)).norm.integrable_sq)
    (((hG.sub hH).norm.integrable_sq).const_mul _)
  filter_upwards [hb] with x hx
  change ‖A x (G x) - A x (H x)‖ ^ 2 ≤ C ^ 2 * ‖G x - H x‖ ^ 2
  rw [← map_sub, ← mul_pow]
  exact pow_le_pow_left₀ (norm_nonneg _) ((A x).le_opNorm (G x - H x) |>.trans
    (mul_le_mul_of_nonneg_right hx (norm_nonneg _))) 2

theorem smooth_weak (T : Space d ≃ₜ Space d) (hT : ContDiff ℝ ∞ T)
    {f : Space d → ℝ} (hf : ContDiff ℝ ∞ f) (hc : HasCompactSupport f) :
    HasH1Gradient O (f ∘ T) (fun x => field T x (gradient f (T x))) := by
  have hh := hasH1Gradient_test (K := O) (hf.comp hT) (hc.comp_homeomorph T)
  exact hh.congr (Eventually.of_forall fun _ => rfl)
    (Eventually.of_forall (gradient_comp (hT.differentiable (by simp)) (hf.differentiable (by simp))))

end HotSpots.VolumePullback
