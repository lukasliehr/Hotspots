import HotSpots.Core.Normalization.CoreProductForwardRatio
import HotSpots.Core.Normalization.CylinderChangedHeat

/-! The exact forcing term of the actual reference heat when tested in the core weight. -/
noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2000000
open MeasureTheory Set Filter Metric
namespace HotSpots.CoreProduct
open Cylinder WeightedSobolev

theorem logarithmicDrift_memLp {n : ℕ} {A R : ℝ}
    (W : Weight (domain A (ball (0 : Space n) R))) {a : Space n → ℝ}
    (ha : ContDiff ℝ 1 a) (u : graph W) :
    MemLp (fun z => inner ℝ (gradientMap W u z) (gradient (logarithmicRatio a) z)) 2 W.measure := by
  have hd := continuous_gradient (logarithmicRatio_contDiff ha)
  obtain ⟨C, hC⟩ := (domain_bounded (isBounded_ball (x := (0 : Space n)) (r := R))).isCompact_closure.exists_bound_of_continuousOn
    hd.continuousOn
  apply (Lp.memLp (gradientMap W u)).of_le_mul (c := C)
    ((Lp.memLp (gradientMap W u)).1.inner hd.aestronglyMeasurable)
  filter_upwards [W.ae_iff.mpr (ae_restrict_mem (domain_open isOpen_ball).measurableSet)] with z hz
  rw [Real.norm_eq_abs]
  exact (abs_real_inner_le_norm _ _).trans (by
    simpa only [mul_comm] using mul_le_mul_of_nonneg_left (hC z (subset_closure hz)) (norm_nonneg (gradientMap W u z)))

theorem changedHeat_weak {n : ℕ} {A R : ℝ} (hA : 0 < A) (ε : ℝ) (hn : 0 < n) (hR : 0 < R)
    (W : Weight (domain A (ball (0 : Space n) R))) {a : Space n → ℝ} (ha : ContDiff ℝ 1 a)
    (hw : (fun z => (W.density z : ℝ)) =ᵐ[volume.restrict (domain A (ball 0 R))]
      ConditionalKernel.jointDensity ε a)
    (f : ScalarL2 (weight hA ε hn hR)) {t : ℝ} (ht : 0 < t)
    (v : mixedSpace hA isOpen_ball isBounded_ball (convex_ball _ _) (nonempty_ball.mpr hR) W) :
    inner ℝ (changedHeatDerivative hA isOpen_ball isBounded_ball (convex_ball _ _) (nonempty_ball.mpr hR)
      (weight hA ε hn hR) W f t) (scalarMap W v.val) +
      energy W (changedHeatLift hA isOpen_ball isBounded_ball (convex_ball _ _) (nonempty_ball.mpr hR)
        (weight hA ε hn hR) W f t).val v.val =
    ∫ z, inner ℝ (gradientMap W
      (changedHeatLift hA isOpen_ball isBounded_ball (convex_ball _ _) (nonempty_ball.mpr hR)
        (weight hA ε hn hR) W f t).val z) (gradient (logarithmicRatio a) z) * scalarMap W v.val z ∂W.measure := by
  let V := weight hA ε hn hR
  let u := heatCurveLift hA isOpen_ball isBounded_ball (convex_ball _ _) (nonempty_ball.mpr hR) V f t
  let F := heatCurveDerivative hA isOpen_ball isBounded_ball (convex_ball _ _) (nonempty_ball.mpr hR) V f t
  let U := changeWeight V W u.val
  have hu : ∀ v : mixedSpace hA isOpen_ball isBounded_ball (convex_ball _ _) (nonempty_ball.mpr hR) V,
      energy V u.val v.val = inner ℝ (-F) (scalarMap V v.val) := by
    intro v
    have hh := heatCurveDerivative_weak hA isOpen_ball isBounded_ball (convex_ball _ _) (nonempty_ball.mpr hR) V f ht v
    rw [inner_neg_left]
    simpa only [neg_neg] using (congrArg Neg.neg hh).symm
  have hσ := forwardRatio_contDiff hA ε hn hR ha
  obtain ⟨C, D, hC, hD⟩ := forwardRatio_bounds hA ε hn hR ha V
  have hmem : MemLp (fun z => inner ℝ (gradientMap W U z) (-gradient (logarithmicRatio a) z)) 2 W.measure := by
    have he : (fun z => inner ℝ (gradientMap W U z) (-gradient (logarithmicRatio a) z)) =
        -(fun z => inner ℝ (gradientMap W U z) (gradient (logarithmicRatio a) z)) := by
      funext z
      exact inner_neg_right _ _
    rw [he]
    exact (logarithmicDrift_memLp W ha U).neg
  have hh := mixed_weak_change_density_source hA isOpen_ball isBounded_ball (convex_ball _ _)
    (nonempty_ball.mpr hR) V W hσ.contDiffOn hσ.continuous.continuousOn hC hD
    (forwardRatio_density hA ε hn hR W hw) (fun z => -gradient (logarithmicRatio a) z)
    (Eventually.of_forall (forwardRatio_gradient hA ε hn hR ha)) u (-F) hu hmem v
  simp only [map_neg, inner_neg_left, inner_neg_right, neg_mul, integral_neg] at hh
  change inner ℝ (V.changeL2 W F) (scalarMap W v.val) + energy W U v.val =
    ∫ z, inner ℝ (gradientMap W U z) (gradient (logarithmicRatio a) z) * scalarMap W v.val z ∂W.measure
  change energy W U v.val = -inner ℝ (V.changeL2 W F) (scalarMap W v.val) -
    -(∫ z, inner ℝ (gradientMap W U z) (gradient (logarithmicRatio a) z) * scalarMap W v.val z ∂W.measure) at hh
  linarith

end HotSpots.CoreProduct
