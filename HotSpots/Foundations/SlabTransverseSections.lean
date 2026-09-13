import HotSpots.Foundations.CylinderTransverseSections
import HotSpots.Foundations.SlabIntegration

/-! Full transverse Sobolev sections on slabs with arbitrary axial endpoints. -/
noncomputable section
set_option autoImplicit false
open MeasureTheory Set Filter
open scoped Topology ContDiff
namespace HotSpots.Cylinder
variable {n : ℕ} {a b : ℝ} {B : Set (Space n)}

theorem point_slab_swap_restrict (a b : ℝ) (B : Set (Space n)) :
    MeasurePreserving (fun z : Space n × ℝ => point n (z.2, z.1))
      ((volume.restrict B).prod (volume.restrict (Ioo a b)))
      (volume.restrict (slab a b B)) :=
  (point_slab_restrict a b B).comp (Measure.measurePreserving_swap
    (μ := volume.restrict B) (ν := volume.restrict (Ioo a b)))

theorem slab_weak_pair_transverse_sections (hab : a < b) (ho : IsOpen B)
    (hb : Bornology.IsBounded B) (hc : Convex ℝ B) (hn : B.Nonempty)
    {f : Space (n + 1) → ℝ} {G : Space (n + 1) → Space (n + 1)}
    (hf : HasH1Gradient (slab a b B) f G) :
    ∀ᵐ x ∂volume.restrict (Ioo a b), HasH1Gradient B
      (fun y => f (point n (x, y)))
      (fun y => transverse n (G (point n (x, y)))) := by
  obtain ⟨u, hu, hs, hG⟩ := Sobolev.exists_smooth_approximation
    (slab_open ho) (slab_bounded hb) (slab_convex hc) (slab_nonempty hab hn) hf
  let μ := (volume.restrict B).prod (volume.restrict (Ioo a b))
  let P := fun z : Space n × ℝ => point n (z.2, z.1)
  have hP : MeasurableEmbedding P :=
    (point n).toHomeomorph.measurableEmbedding.comp
      (Homeomorph.prodComm (Space n) ℝ).measurableEmbedding
  have hfu (j : ℕ) : MemLp (fun z => u j (P z)) 2 μ :=
    (hu j).2.2.1.comp_measurePreserving (point_slab_swap_restrict a b B)
  have hff : MemLp (fun z => f (P z)) 2 μ :=
    hf.1.comp_measurePreserving (point_slab_swap_restrict a b B)
  have hgu (j : ℕ) : MemLp (fun z => gradient (u j) (P z)) 2 μ :=
    (hu j).2.2.2.1.comp_measurePreserving (point_slab_swap_restrict a b B)
  have hgG : MemLp (fun z => G (P z)) 2 μ :=
    hf.2.1.comp_measurePreserving (point_slab_swap_restrict a b B)
  have hau (j : ℕ) : MemLp (fun z => transverse n (gradient (u j) (P z))) 2 μ :=
    (transverse n).comp_memLp' (hgu j)
  have haG : MemLp (fun z => transverse n (G (P z))) 2 μ :=
    (transverse n).comp_memLp' hgG
  apply Sobolev.hasH1Gradient_sections_of_approximation hfu hff hau haG
    (fun j => Eventually.of_forall fun x =>
      transverse_section_weak_pair ho hb ((hu j).1.of_le (by simp)) x)
  · have he (j : ℕ) :
        (∫ z, ‖u j (P z) - f (P z)‖ ^ 2 ∂μ) =
          ∫ z in slab a b B, ‖u j z - f z‖ ^ 2 :=
      (point_slab_swap_restrict a b B).integral_comp hP (fun z => ‖u j z - f z‖ ^ 2)
    convert hs using 1
    funext j
    exact he j
  · have he (j : ℕ) :
        (∫ z, ‖gradient (u j) (P z) - G (P z)‖ ^ 2 ∂μ) =
          ∫ z in slab a b B, ‖gradient (u j) z - G z‖ ^ 2 :=
      (point_slab_swap_restrict a b B).integral_comp hP
        (fun z => ‖gradient (u j) z - G z‖ ^ 2)
    have ht : Tendsto
        (fun j => ∫ z, ‖gradient (u j) (P z) - G (P z)‖ ^ 2 ∂μ)
        atTop (𝓝 0) := by
      simpa only [he] using hG
    apply squeeze_zero (fun j => integral_nonneg fun _ => sq_nonneg _) _ ht
    intro j
    apply integral_mono ((hau j).sub haG).norm.integrable_sq
      ((hgu j).sub hgG).norm.integrable_sq
    intro z
    change ‖transverse n (gradient (u j) (P z)) - transverse n (G (P z))‖ ^ 2 ≤
      ‖gradient (u j) (P z) - G (P z)‖ ^ 2
    rw [← map_sub]
    exact (sq_le_sq₀ (norm_nonneg _) (norm_nonneg _)).mpr (transverse_norm_le n _)

end HotSpots.Cylinder
