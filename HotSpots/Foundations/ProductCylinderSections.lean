import HotSpots.Foundations.ProductCylinderGeometry
import HotSpots.Foundations.SobolevProductSections
import HotSpots.Foundations.ConvexSmoothDensity

/-! Actual full weak pairs have full-dimensional base sections on bounded
convex product cylinders. No boundary value is imposed on those sections. -/
noncomputable section
set_option autoImplicit false
open MeasureTheory Set Filter
open scoped Topology ContDiff

namespace HotSpots.ProductCylinder
open Barrel
variable {k p : ℕ} {D : Set (Space k)} {B : Set (Space p)}

theorem weak_pair_base_sections (hD : IsBoundedConvexDomain D) (hB : IsBoundedConvexDomain B)
    {f : Space (k + p) → ℝ} {G : Space (k + p) → Space (k + p)}
    (hf : HasH1Gradient (domain D B) f G) :
    ∀ᵐ w ∂volume.restrict B, HasH1Gradient D
      (fun x => f (point k p (x,w))) (fun x => baseMap k p (G (point k p (x,w)))) := by
  obtain ⟨u, hu, hs, hG⟩ := Sobolev.exists_smooth_approximation
    (domain_open hD.2.1 hB.2.1) (domain_bounded hD.2.2.1 hB.2.2.1)
    (domain_convex hD.2.2.2 hB.2.2.2) (domain_nonempty hD.1 hB.1) hf
  let μ := (volume.restrict D).prod (volume.restrict B)
  have hfu (j : ℕ) : MemLp (fun z => u j (point k p z)) 2 μ :=
    (hu j).2.2.1.comp_measurePreserving (point_restrict D B)
  have hff : MemLp (fun z => f (point k p z)) 2 μ :=
    hf.1.comp_measurePreserving (point_restrict D B)
  have hgu (j : ℕ) : MemLp (fun z => gradient (u j) (point k p z)) 2 μ :=
    (hu j).2.2.2.1.comp_measurePreserving (point_restrict D B)
  have hgG : MemLp (fun z => G (point k p z)) 2 μ :=
    hf.2.1.comp_measurePreserving (point_restrict D B)
  have hau (j : ℕ) : MemLp (fun z => baseMap k p (gradient (u j) (point k p z))) 2 μ :=
    (baseMap k p).comp_memLp' (hgu j)
  have haG : MemLp (fun z => baseMap k p (G (point k p z))) 2 μ :=
    (baseMap k p).comp_memLp' hgG
  apply Sobolev.hasH1Gradient_sections_of_approximation hfu hff hau haG
    (fun j => Eventually.of_forall fun w =>
      base_section_weak_pair hD.2.1 hD.2.2.1 ((hu j).1.of_le (by simp)) w)
  · have he (j : ℕ) :
        (∫ z, ‖u j (point k p z) - f (point k p z)‖ ^ 2 ∂μ) =
          ∫ z in domain D B, ‖u j z - f z‖ ^ 2 :=
      (point_restrict D B).integral_comp
        (point k p).toHomeomorph.measurableEmbedding (fun z => ‖u j z - f z‖ ^ 2)
    convert hs using 1
    funext j
    exact he j
  · have he (j : ℕ) :
        (∫ z, ‖gradient (u j) (point k p z) - G (point k p z)‖ ^ 2 ∂μ) =
          ∫ z in domain D B, ‖gradient (u j) z - G z‖ ^ 2 :=
      (point_restrict D B).integral_comp
        (point k p).toHomeomorph.measurableEmbedding (fun z => ‖gradient (u j) z - G z‖ ^ 2)
    have ht : Tendsto
        (fun j => ∫ z, ‖gradient (u j) (point k p z) - G (point k p z)‖ ^ 2 ∂μ) atTop (𝓝 0) := by
      simpa only [he] using hG
    apply squeeze_zero (fun j => integral_nonneg fun _ => sq_nonneg _) _ ht
    intro j
    apply integral_mono ((hau j).sub haG).norm.integrable_sq ((hgu j).sub hgG).norm.integrable_sq
    intro z
    change ‖baseMap k p (gradient (u j) (point k p z)) - baseMap k p (G (point k p z))‖ ^ 2 ≤
      ‖gradient (u j) (point k p z) - G (point k p z)‖ ^ 2
    rw [← map_sub]
    exact (sq_le_sq₀ (norm_nonneg _) (norm_nonneg _)).mpr (baseMap_norm_le k p _)

end HotSpots.ProductCylinder

