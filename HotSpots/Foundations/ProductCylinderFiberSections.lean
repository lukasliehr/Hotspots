import HotSpots.Foundations.ProductCylinderSections

/-! The complementary full-dimensional fiber sections of actual weak pairs. -/
noncomputable section
set_option autoImplicit false
open MeasureTheory Set Filter
open scoped Topology ContDiff

namespace HotSpots.ProductCylinder
open Barrel
variable {k p : ℕ} {D : Set (Space k)} {B : Set (Space p)}

theorem fiber_section_gradient {f : Space (k + p) → ℝ} (hf : Differentiable ℝ f)
    (x : Space k) (w : Space p) :
    gradient (fun v => f (point k p (x,v))) w = fiberMap k p (gradient f (point k p (x,w))) := by
  have hp : HasFDerivAt (fun v => point k p (x,v)) (fiberInclusion k p) w := by
    simp_rw [point_eq]
    simpa only [zero_add] using (fiberInclusion k p).hasFDerivAt.const_add (baseInclusion k p x)
  have hd := (hf (point k p (x,w))).hasFDerivAt.comp w hp
  change HasFDerivAt (fun v => f (point k p (x,v))) _ w at hd
  apply ext_inner_right ℝ
  intro v
  rw [inner_gradient_left, hd.fderiv]
  change (fderiv ℝ f (point k p (x,w))) (fiberInclusion k p v) = _
  rw [← inner_gradient_left, real_inner_comm, fiberInclusion_inner, real_inner_comm]

theorem fiber_section_weak_pair (ho : IsOpen B) (hb : Bornology.IsBounded B)
    {f : Space (k + p) → ℝ} (hf : ContDiff ℝ 1 f) (x : Space k) :
    HasH1Gradient B (fun w => f (point k p (x,w)))
      (fun w => fiberMap k p (gradient f (point k p (x,w)))) := by
  have hc : ContDiff ℝ 1 (fun w => f (point k p (x,w))) :=
    hf.comp ((point k p).contDiff.comp (contDiff_const.prodMk contDiff_id))
  have h := bounded_contDiff_hasH1Gradient ho hb hc
  have he : gradient (fun w => f (point k p (x,w))) =
      (fun w => fiberMap k p (gradient f (point k p (x,w)))) :=
    funext fun w => fiber_section_gradient (hf.differentiable (by simp)) x w
  rwa [he] at h

theorem point_swap_restrict (D : Set (Space k)) (B : Set (Space p)) :
    MeasurePreserving (fun z : Space p × Space k => point k p (z.2,z.1))
      ((volume.restrict B).prod (volume.restrict D)) (volume.restrict (domain D B)) :=
  (point_restrict D B).comp (Measure.measurePreserving_swap (μ := volume.restrict B)
    (ν := volume.restrict D))

theorem weak_pair_fiber_sections (hD : IsBoundedConvexDomain D) (hB : IsBoundedConvexDomain B)
    {f : Space (k + p) → ℝ} {G : Space (k + p) → Space (k + p)}
    (hf : HasH1Gradient (domain D B) f G) :
    ∀ᵐ x ∂volume.restrict D, HasH1Gradient B
      (fun w => f (point k p (x,w))) (fun w => fiberMap k p (G (point k p (x,w)))) := by
  obtain ⟨u, hu, hs, hG⟩ := Sobolev.exists_smooth_approximation
    (domain_open hD.2.1 hB.2.1) (domain_bounded hD.2.2.1 hB.2.2.1)
    (domain_convex hD.2.2.2 hB.2.2.2) (domain_nonempty hD.1 hB.1) hf
  let μ := (volume.restrict B).prod (volume.restrict D)
  let P := fun z : Space p × Space k => point k p (z.2,z.1)
  have hP : MeasurableEmbedding P :=
    (point k p).toHomeomorph.measurableEmbedding.comp
      (Homeomorph.prodComm (Space p) (Space k)).measurableEmbedding
  have hfu (j : ℕ) : MemLp (fun z => u j (P z)) 2 μ :=
    (hu j).2.2.1.comp_measurePreserving (point_swap_restrict D B)
  have hff : MemLp (fun z => f (P z)) 2 μ :=
    hf.1.comp_measurePreserving (point_swap_restrict D B)
  have hgu (j : ℕ) : MemLp (fun z => gradient (u j) (P z)) 2 μ :=
    (hu j).2.2.2.1.comp_measurePreserving (point_swap_restrict D B)
  have hgG : MemLp (fun z => G (P z)) 2 μ :=
    hf.2.1.comp_measurePreserving (point_swap_restrict D B)
  have hau (j : ℕ) : MemLp (fun z => fiberMap k p (gradient (u j) (P z))) 2 μ :=
    (fiberMap k p).comp_memLp' (hgu j)
  have haG : MemLp (fun z => fiberMap k p (G (P z))) 2 μ :=
    (fiberMap k p).comp_memLp' hgG
  apply Sobolev.hasH1Gradient_sections_of_approximation hfu hff hau haG
    (fun j => Eventually.of_forall fun x =>
      fiber_section_weak_pair hB.2.1 hB.2.2.1 ((hu j).1.of_le (by simp)) x)
  · have he (j : ℕ) :
        (∫ z, ‖u j (P z) - f (P z)‖ ^ 2 ∂μ) =
          ∫ z in domain D B, ‖u j z - f z‖ ^ 2 :=
      (point_swap_restrict D B).integral_comp hP (fun z => ‖u j z - f z‖ ^ 2)
    convert hs using 1
    funext j
    exact he j
  · have he (j : ℕ) :
        (∫ z, ‖gradient (u j) (P z) - G (P z)‖ ^ 2 ∂μ) =
          ∫ z in domain D B, ‖gradient (u j) z - G z‖ ^ 2 :=
      (point_swap_restrict D B).integral_comp hP (fun z => ‖gradient (u j) z - G z‖ ^ 2)
    have ht : Tendsto
        (fun j => ∫ z, ‖gradient (u j) (P z) - G (P z)‖ ^ 2 ∂μ) atTop (𝓝 0) := by
      simpa only [he] using hG
    apply squeeze_zero (fun j => integral_nonneg fun _ => sq_nonneg _) _ ht
    intro j
    apply integral_mono ((hau j).sub haG).norm.integrable_sq ((hgu j).sub hgG).norm.integrable_sq
    intro z
    change ‖fiberMap k p (gradient (u j) (P z)) - fiberMap k p (G (P z))‖ ^ 2 ≤
      ‖gradient (u j) (P z) - G (P z)‖ ^ 2
    rw [← map_sub]
    exact (sq_le_sq₀ (norm_nonneg _) (norm_nonneg _)).mpr (fiberMap_norm_le k p _)

end HotSpots.ProductCylinder

