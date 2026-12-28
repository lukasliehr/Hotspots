import HotSpots.Sobolev.Calculus.FixedMultiplierLimits
import HotSpots.Core.SpectralGap.LocalClassicalGradient
import HotSpots.Sobolev.Approximation.ConvexSmoothDensity

/-! Bounded C1 functions on a convex open domain multiply the actual weak
graph, with the exact product gradient and no global extension assumption. -/

noncomputable section
set_option autoImplicit false
open MeasureTheory Set Filter
open scoped Topology

namespace HotSpots

variable {d : ℕ} {K : Set (Space d)} {η f : Space d → ℝ} {G : Space d → Space d} {C D : ℝ}

theorem gradient_aestronglyMeasurable_of_contDiffOn (ho : IsOpen K) (hη : ContDiffOn ℝ 1 η K) :
    AEStronglyMeasurable (gradient η) (volume.restrict K) := by
  apply ContinuousOn.aestronglyMeasurable _ ho.measurableSet
  exact (InnerProductSpace.toDual ℝ (Space d)).symm.continuous.comp_continuousOn
    (hη.continuousOn_fderiv_of_isOpen ho le_rfl)

theorem gradient_mul_at {x : Space d} (hη : DifferentiableAt ℝ η x) (hf : DifferentiableAt ℝ f x) :
    gradient (fun y => η y * f y) x = η x • gradient f x + f x • gradient η x := by
  apply ext_inner_right ℝ
  intro v
  rw [inner_gradient_left]
  change (fderiv ℝ (η * f) x) v = _
  rw [fderiv_mul hη hf, inner_add_left, real_inner_smul_left,
    real_inner_smul_left, inner_gradient_left, inner_gradient_left]
  rfl

theorem local_product_hasH1Gradient (ho : IsOpen K) (hη : ContDiffOn ℝ 1 η K)
    (hb : ∀ᵐ x ∂volume.restrict K, ‖η x‖ ≤ C) (hd : ∀ᵐ x ∂volume.restrict K, ‖gradient η x‖ ≤ D)
    (hf : ContDiffOn ℝ 1 f K) (hf₂ : MemLp f 2 (volume.restrict K))
    (hG₂ : MemLp (gradient f) 2 (volume.restrict K)) :
    HasH1Gradient K (fun x => η x * f x) (fun x => η x • gradient f x + f x • gradient η x) := by
  have hηm := hη.continuousOn.aestronglyMeasurable (μ := volume) ho.measurableSet
  have hηg := gradient_aestronglyMeasurable_of_contDiffOn ho hη
  have hprod := L2Composition.bounded_smul_memLp hηm hf₂ hb
  have hgrad := (L2Composition.bounded_smul_memLp hηm hG₂ hb).add (L2VectorMultiplier.memLp (gradient η) hηg hd hf₂)
  have he : gradient (fun x => η x * f x) =ᵐ[volume.restrict K]
      (fun x => η x • gradient f x + f x • gradient η x) := by
    filter_upwards [ae_restrict_mem ho.measurableSet] with x hx
    exact gradient_mul_at ((hη.differentiableOn (by norm_num) x hx).differentiableAt (ho.mem_nhds hx))
      ((hf.differentiableOn (by norm_num) x hx).differentiableAt (ho.mem_nhds hx))
  exact (hasH1Gradient_of_differentiableOn ho
    ((hη.differentiableOn (by norm_num)).mul (hf.differentiableOn (by norm_num))) hprod
    (MemLp.ae_eq he.symm hgrad)).congr EventuallyEq.rfl he

theorem HasH1Gradient.c1_mul (hf : HasH1Gradient K f G)
    (ho : IsOpen K) (hK : Bornology.IsBounded K) (hc : Convex ℝ K) (hn : K.Nonempty)
    (hη : ContDiffOn ℝ 1 η K) (hb : ∀ᵐ x ∂volume.restrict K, ‖η x‖ ≤ C)
    (hd : ∀ᵐ x ∂volume.restrict K, ‖gradient η x‖ ≤ D) :
    HasH1Gradient K (fun x => η x * f x) (fun x => η x • G x + f x • gradient η x) := by
  obtain ⟨u, hu, hs, hv⟩ := Sobolev.exists_smooth_approximation ho hK hc hn hf
  have hηm := hη.continuousOn.aestronglyMeasurable (μ := volume) ho.measurableSet
  have hηg := gradient_aestronglyMeasurable_of_contDiffOn ho hη
  have hηG := L2Composition.bounded_smul_memLp hηm hf.2.1 hb
  have hfg := L2VectorMultiplier.memLp (gradient η) hηg hd hf.1
  apply Sobolev.hasH1Gradient_of_integral_tendsto (l := atTop)
    (f := fun i x => η x * u i x) (G := fun i x => η x • gradient (u i) x + u i x • gradient η x)
    (fun i => local_product_hasH1Gradient ho hη hb hd ((hu i).1.of_le (by simp)).contDiffOn
      (hu i).2.2.1 (hu i).2.2.2.1)
    (L2Composition.bounded_smul_memLp hηm hf.1 hb) (hηG.add hfg)
  · exact L2Composition.fixed_smul_error_tendsto hηm hb (fun i => (hu i).2.2.1) hf.1 hs
  · exact L2Composition.add_error_tendsto
      (fun i => L2Composition.bounded_smul_memLp hηm (hu i).2.2.2.1 hb)
      (fun i => L2VectorMultiplier.memLp (gradient η) hηg hd (hu i).2.2.1) hηG hfg
      (L2Composition.fixed_smul_error_tendsto hηm hb (fun i => (hu i).2.2.2.1) hf.2.1 hv)
      (L2Composition.fixed_vector_error_tendsto hηg hd (fun i => (hu i).2.2.1) hf.1 hs)

namespace WeightedSobolev

theorem HasWeightedH1Gradient.c1_mul (W : Weight K) (hf : HasWeightedH1Gradient W f G)
    (ho : IsOpen K) (hK : Bornology.IsBounded K) (hc : Convex ℝ K) (hn : K.Nonempty)
    (hη : ContDiffOn ℝ 1 η K) (hb : ∀ᵐ x ∂W.measure, ‖η x‖ ≤ C)
    (hd : ∀ᵐ x ∂W.measure, ‖gradient η x‖ ≤ D) :
    HasWeightedH1Gradient W (fun x => η x * f x) (fun x => η x • G x + f x • gradient η x) :=
  (hasWeightedH1Gradient_iff W).mpr (((hasWeightedH1Gradient_iff W).mp hf).c1_mul
    ho hK hc hn hη (W.ae_iff.mp hb) (W.ae_iff.mp hd))

theorem c1_hasWeightedH1Gradient (W : Weight K) [IsFiniteMeasure (volume.restrict K)]
    (ho : IsOpen K) (hK : Bornology.IsBounded K) (hc : Convex ℝ K) (hn : K.Nonempty)
    (hη : ContDiffOn ℝ 1 η K) (hb : ∀ᵐ x ∂W.measure, ‖η x‖ ≤ C)
    (hd : ∀ᵐ x ∂W.measure, ‖gradient η x‖ ≤ D) : HasWeightedH1Gradient W η (gradient η) := by
  have h := (hasWeightedH1Gradient_const W 1).c1_mul W ho hK hc hn hη hb hd
  simpa only [mul_one, smul_zero, one_smul, zero_add] using h

end WeightedSobolev
end HotSpots
