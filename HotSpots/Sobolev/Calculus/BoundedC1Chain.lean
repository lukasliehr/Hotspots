import HotSpots.Sobolev.Calculus.BoundedL2Composition
import HotSpots.Sobolev.Approximation.ConvexSmoothDensity

/-! The bounded C1 chain rule for the original distributional weak gradient
on bounded open convex domains, including all equivalent positive weights. -/

noncomputable section
set_option autoImplicit false
open MeasureTheory Set Filter
open scoped Topology ContDiff NNReal

namespace HotSpots

variable {d : ℕ} {K : Set (Space d)}

theorem gradient_scalar_comp {F : ℝ → ℝ} {u : Space d → ℝ}
    (hF : ContDiff ℝ 1 F) (hu : ContDiff ℝ 1 u) (x : Space d) :
    gradient (F ∘ u) x = deriv F (u x) • gradient u x := by
  have hd := ((hF.differentiable (by norm_num) (u x)).hasDerivAt).comp_hasFDerivAt x
    ((hu.differentiable (by norm_num) x).hasFDerivAt)
  apply ext_inner_right ℝ
  intro v
  rw [inner_gradient_left, real_inner_smul_left, inner_gradient_left, hd.fderiv]
  rfl

theorem hasH1Gradient_classical_bounded_chain [IsFiniteMeasure (volume.restrict K)]
    {F : ℝ → ℝ} {C : ℝ≥0} (hF : ContDiff ℝ 1 F) (hb : ∀ t, ‖deriv F t‖ ≤ C)
    {u : Space d → ℝ} (hu : ContDiff ℝ 1 u)
    (hw : HasH1Gradient K u (gradient u)) :
    HasH1Gradient K (F ∘ u) (fun x => deriv F (u x) • gradient u x) := by
  have hLip : LipschitzWith C F := lipschitzWith_of_nnnorm_deriv_le
    (hF.differentiable (by norm_num)) (fun t => show ‖deriv F t‖₊ ≤ C from hb t)
  have hg : MemLp (fun x => deriv F (u x) • gradient u x) 2 (volume.restrict K) :=
    L2Composition.bounded_smul_memLp (hF.continuous_deriv_one.comp_aestronglyMeasurable hw.1.1) hw.2.1
      (Eventually.of_forall fun x => hb (u x))
  have he : gradient (F ∘ u) = fun x => deriv F (u x) • gradient u x :=
    funext (gradient_scalar_comp hF hu)
  rw [← he]
  apply hasH1Gradient_of_contDiff (hF.comp hu) (L2Composition.lipschitz_memLp hLip hw.1)
  rw [he]
  exact hg

theorem HasH1Gradient.comp_bounded_c1 (ho : IsOpen K) (hbounded : Bornology.IsBounded K)
    (hconvex : Convex ℝ K) (hne : K.Nonempty)
    {f : Space d → ℝ} {G : Space d → Space d} (hw : HasH1Gradient K f G)
    {F : ℝ → ℝ} {C : ℝ≥0} (hF : ContDiff ℝ 1 F) (hb : ∀ t, ‖deriv F t‖ ≤ C) :
    HasH1Gradient K (F ∘ f) (fun x => deriv F (f x) • G x) := by
  let : IsFiniteMeasure (volume.restrict K) :=
    ⟨by simpa using hbounded.measure_lt_top (μ := volume)⟩
  have hLip : LipschitzWith C F := lipschitzWith_of_nnnorm_deriv_le
    (hF.differentiable (by norm_num)) (fun t => show ‖deriv F t‖₊ ≤ C from hb t)
  obtain ⟨u, hu, hs, hv⟩ := Sobolev.exists_smooth_approximation ho hbounded hconvex hne hw
  obtain ⟨ns, hns, hae⟩ := Sobolev.exists_subsequence_ae_of_integral_error
    (fun n => (hu n).2.2.1) hw.1 hs
  have hseq n : HasH1Gradient K (F ∘ u (ns n)) (fun x => deriv F (u (ns n) x) • gradient (u (ns n)) x) :=
    hasH1Gradient_classical_bounded_chain hF hb ((hu (ns n)).1.of_le (by simp)) (hu (ns n)).2.2
  apply Sobolev.hasH1Gradient_of_integral_tendsto (l := atTop) hseq (L2Composition.lipschitz_memLp hLip hw.1)
    (L2Composition.bounded_smul_memLp (hF.continuous_deriv_one.comp_aestronglyMeasurable hw.1.1)
      hw.2.1 (Eventually.of_forall fun x => hb (f x)))
  · exact L2Composition.lipschitz_error_tendsto hLip (fun n => (hu (ns n)).2.2.1) hw.1
      (hs.comp hns.tendsto_atTop)
  · exact L2Composition.bounded_coefficient_product_tendsto hF.continuous_deriv_one C.coe_nonneg hb
      (fun n => (hu (ns n)).2.2.1.1) hw.1.1 (fun n => (hu (ns n)).2.2.2.1) hw.2.1 hae
      (hv.comp hns.tendsto_atTop)

theorem bounded_chain_gradient_norm {F : ℝ → ℝ} {C : ℝ≥0} (hb : ∀ t, ‖deriv F t‖ ≤ C)
    (f : Space d → ℝ) (G : Space d → Space d) (x : Space d) :
    ‖deriv F (f x) • G x‖ ≤ C * ‖G x‖ := by
  rw [norm_smul]
  exact mul_le_mul_of_nonneg_right (hb _) (norm_nonneg _)

namespace WeightedSobolev

theorem HasWeightedH1Gradient.comp_bounded_c1 (W : Weight K) (ho : IsOpen K)
    (hbounded : Bornology.IsBounded K) (hconvex : Convex ℝ K) (hne : K.Nonempty)
    {f : Space d → ℝ} {G : Space d → Space d} (hw : HasWeightedH1Gradient W f G)
    {F : ℝ → ℝ} {C : ℝ≥0} (hF : ContDiff ℝ 1 F) (hb : ∀ t, ‖deriv F t‖ ≤ C) :
    HasWeightedH1Gradient W (F ∘ f) (fun x => deriv F (f x) • G x) :=
  (hasWeightedH1Gradient_iff W).mpr (((hasWeightedH1Gradient_iff W).mp hw).comp_bounded_c1
    ho hbounded hconvex hne hF hb)

end WeightedSobolev
end HotSpots
