import HotSpots.Sobolev.Calculus.BoundedL2Composition
import HotSpots.Sobolev.WeakGradient.WeightedSobolev

/-! Multiplication by a bounded smooth scalar preserves the actual weak graph. -/

noncomputable section
set_option autoImplicit false
open MeasureTheory Set Filter
open scoped ContDiff

namespace HotSpots

variable {d : ℕ} {K : Set (Space d)} {f : Space d → ℝ} {G : Space d → Space d}
  {η : Space d → ℝ} {C D : ℝ}

theorem HasH1Gradient.smooth_mul (hf : HasH1Gradient K f G) (hη : ContDiff ℝ ∞ η)
    (hb : ∀ᵐ x ∂volume.restrict K, ‖η x‖ ≤ C)
    (hd : ∀ᵐ x ∂volume.restrict K, ‖gradient η x‖ ≤ D) :
    HasH1Gradient K (fun x => η x * f x) (fun x => η x • G x + f x • gradient η x) := by
  have hηm : AEStronglyMeasurable η (volume.restrict K) := hη.continuous.aestronglyMeasurable
  have hηG := L2Composition.bounded_smul_memLp hηm hf.2.1 hb
  have hηf : MemLp (fun x => η x * f x) 2 (volume.restrict K) := by
    simpa only [smul_eq_mul] using L2Composition.bounded_smul_memLp hηm hf.1 hb
  have hfg : MemLp (fun x => f x • gradient η x) 2 (volume.restrict K) := by
    apply hf.1.of_le_mul (c := D)
      (hf.1.1.smul (continuous_gradient (hη.of_le (by simp))).aestronglyMeasurable)
    filter_upwards [hd] with x hx
    change ‖f x • gradient η x‖ ≤ D * ‖f x‖
    rw [norm_smul, mul_comm]
    exact mul_le_mul_of_nonneg_right hx (norm_nonneg _)
  refine ⟨hηf, hηG.add hfg, ?_⟩
  intro φ hφ hc hs v
  have hφ₂ := test_memLp (K := K) hφ hc
  have hdφ := test_fderiv_memLp (K := K) hφ hc v
  have hi1 : Integrable (fun x => η x * f x * (fderiv ℝ φ x) v) (volume.restrict K) :=
    hηf.integrable_mul hdφ
  have hi2 : Integrable (fun x => inner ℝ (f x • gradient η x) v * φ x) (volume.restrict K) :=
    (hfg.inner_const v).integrable_mul hφ₂
  have hi3 : Integrable (fun x => inner ℝ (η x • G x) v * φ x) (volume.restrict K) :=
    (hηG.inner_const v).integrable_mul hφ₂
  have he := hf.2.2 (η * φ) (hη.mul hφ) hc.mul_left (tsupport_mul_subset_right.trans hs) v
  have hder (x : Space d) : (fderiv ℝ (η * φ) x) v =
      η x * (fderiv ℝ φ x) v + φ x * (fderiv ℝ η x) v := by
    rw [fderiv_mul (hη.differentiable (by simp) x) (hφ.differentiable (by simp) x)]
    rfl
  have hleft : (∫ x in K, f x * (fderiv ℝ (η * φ) x) v) =
      (∫ x in K, η x * f x * (fderiv ℝ φ x) v) +
        ∫ x in K, inner ℝ (f x • gradient η x) v * φ x := by
    rw [← integral_add hi1 hi2]
    apply integral_congr_ae
    filter_upwards [] with x
    rw [hder, real_inner_smul_left, inner_gradient_left]
    ring
  have hright : (∫ x in K, inner ℝ (G x) v * (η * φ) x) =
      ∫ x in K, inner ℝ (η x • G x) v * φ x := by
    apply integral_congr_ae
    filter_upwards [] with x
    simp only [Pi.mul_apply, real_inner_smul_left]
    ring
  have hsum : (∫ x in K, inner ℝ (η x • G x + f x • gradient η x) v * φ x) =
      (∫ x in K, inner ℝ (η x • G x) v * φ x) +
        ∫ x in K, inner ℝ (f x • gradient η x) v * φ x := by
    simp only [inner_add_left, add_mul]
    exact integral_add hi3 hi2
  rw [hleft, hright] at he
  rw [hsum]
  linarith

theorem smooth_mul_compact_support (hηc : HasCompactSupport η) (hs : tsupport η ⊆ K) :
    HasCompactSupport (fun x => η x * f x) ∧ tsupport (fun x => η x * f x) ⊆ K :=
  ⟨hηc.mul_right, tsupport_mul_subset_left.trans hs⟩

namespace WeightedSobolev

theorem HasWeightedH1Gradient.smooth_mul (W : Weight K) (hf : HasWeightedH1Gradient W f G)
    (hη : ContDiff ℝ ∞ η) (hb : ∀ᵐ x ∂W.measure, ‖η x‖ ≤ C)
    (hd : ∀ᵐ x ∂W.measure, ‖gradient η x‖ ≤ D) :
    HasWeightedH1Gradient W (fun x => η x * f x) (fun x => η x • G x + f x • gradient η x) :=
  (hasWeightedH1Gradient_iff W).mpr (((hasWeightedH1Gradient_iff W).mp hf).smooth_mul hη
    (W.ae_iff.mp hb) (W.ae_iff.mp hd))

def smoothMultiply (W : Weight K) (hη : ContDiff ℝ ∞ η)
    (hb : ∀ᵐ x ∂W.measure, ‖η x‖ ≤ C) (hd : ∀ᵐ x ∂W.measure, ‖gradient η x‖ ≤ D)
    (u : graph W) : graph W :=
  ofHasH1Gradient W ((hasH1Gradient W u).smooth_mul hη (W.ae_iff.mp hb) (W.ae_iff.mp hd))

theorem smoothMultiply_scalar (W : Weight K) (hη : ContDiff ℝ ∞ η)
    (hb : ∀ᵐ x ∂W.measure, ‖η x‖ ≤ C) (hd : ∀ᵐ x ∂W.measure, ‖gradient η x‖ ≤ D)
    (u : graph W) : scalarMap W (smoothMultiply W hη hb hd u) =ᵐ[W.measure]
      (fun x => η x * scalarMap W u x) := scalar_ofHasH1Gradient W _

theorem smoothMultiply_gradient (W : Weight K) (hη : ContDiff ℝ ∞ η)
    (hb : ∀ᵐ x ∂W.measure, ‖η x‖ ≤ C) (hd : ∀ᵐ x ∂W.measure, ‖gradient η x‖ ≤ D)
    (u : graph W) : gradientMap W (smoothMultiply W hη hb hd u) =ᵐ[W.measure]
      (fun x => η x • gradientMap W u x + scalarMap W u x • gradient η x) :=
  gradient_ofHasH1Gradient W _

end WeightedSobolev
end HotSpots
