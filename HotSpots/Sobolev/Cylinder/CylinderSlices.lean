import HotSpots.Sobolev.Cylinder.CylinderAxialDerivative
import HotSpots.Sobolev.Cylinder.RealWeakDerivativeLimit
import HotSpots.Sobolev.Approximation.ConvexSmoothDensity

/-! Actual weak-gradient pairs on the Euclidean cylinder have genuine
one-dimensional weak pairs on almost every fiber. Smooth density, exact
Fubini and the closed interval graph discharge every approximation premise. -/

noncomputable section
set_option autoImplicit false
open MeasureTheory Set Filter
open scoped Topology ContDiff

namespace HotSpots.Cylinder

variable {n : ℕ} {A : ℝ} {B : Set (Space n)}

theorem weak_pair_sections (hA : 0 < A) (ho : IsOpen B) (hb : Bornology.IsBounded B)
    (hc : Convex ℝ B) (hn : B.Nonempty) {f : Space (n + 1) → ℝ} {G : Space (n + 1) → Space (n + 1)}
    (hf : HasH1Gradient (domain A B) f G) :
    ∀ᵐ y ∂volume.restrict B, RealLine.HasWeakDerivative (Ioo 0 A)
      (fun x => f (point n (x, y))) (fun x => axial n (G (point n (x, y)))) := by
  obtain ⟨u, hu, hs, hG⟩ := Sobolev.exists_smooth_approximation
    (domain_open ho) (domain_bounded hb) (domain_convex hc) (domain_nonempty hA hn) hf
  let μ := (volume.restrict (Ioo 0 A)).prod (volume.restrict B)
  have hfu (j : ℕ) : MemLp (fun z => u j (point n z)) 2 μ :=
    (hu j).2.2.1.comp_measurePreserving (point_restrict A B)
  have hff : MemLp (fun z => f (point n z)) 2 μ := hf.1.comp_measurePreserving (point_restrict A B)
  have hgu (j : ℕ) : MemLp (fun z => gradient (u j) (point n z)) 2 μ :=
    (hu j).2.2.2.1.comp_measurePreserving (point_restrict A B)
  have hgG : MemLp (fun z => G (point n z)) 2 μ := hf.2.1.comp_measurePreserving (point_restrict A B)
  have hau (j : ℕ) : MemLp (fun z => axial n (gradient (u j) (point n z))) 2 μ :=
    (axial n).comp_memLp' (hgu j)
  have haG : MemLp (fun z => axial n (G (point n z))) 2 μ := (axial n).comp_memLp' hgG
  apply Interval.hasWeakDerivative_sections_of_approximation hfu hff hau haG
    (fun j => Eventually.of_forall fun y => section_weak_pair hA.le ((hu j).1.of_le (by simp)) y)
  · have he (j : ℕ) :
        (∫ z, ‖u j (point n z) - f (point n z)‖ ^ 2 ∂μ) =
          ∫ z in domain A B, ‖u j z - f z‖ ^ 2 :=
      integral_point A B (fun z => ‖u j z - f z‖ ^ 2)
    convert hs using 1
    funext j
    exact he j
  · have he (j : ℕ) :
        (∫ z, ‖gradient (u j) (point n z) - G (point n z)‖ ^ 2 ∂μ) =
          ∫ z in domain A B, ‖gradient (u j) z - G z‖ ^ 2 :=
      integral_point A B (fun z => ‖gradient (u j) z - G z‖ ^ 2)
    have ht : Tendsto
        (fun j => ∫ z, ‖gradient (u j) (point n z) - G (point n z)‖ ^ 2 ∂μ) atTop (𝓝 0) := by
      simpa only [he] using hG
    apply squeeze_zero (fun j => integral_nonneg fun _ => sq_nonneg _) _ ht
    intro j
    apply integral_mono ((hau j).sub haG).norm.integrable_sq ((hgu j).sub hgG).norm.integrable_sq
    intro z
    change ‖axial n (gradient (u j) (point n z)) - axial n (G (point n z))‖ ^ 2 ≤
      ‖gradient (u j) (point n z) - G (point n z)‖ ^ 2
    rw [← map_sub]
    exact (sq_le_sq₀ (norm_nonneg _) (norm_nonneg _)).mpr (axial_norm_le n _)

theorem ac_sections (hA : 0 < A) (ho : IsOpen B) (hb : Bornology.IsBounded B)
    (hc : Convex ℝ B) (hn : B.Nonempty) {f : Space (n + 1) → ℝ} {G : Space (n + 1) → Space (n + 1)}
    (hf : HasH1Gradient (domain A B) f G) :
    ∀ᵐ y ∂volume.restrict B, ∃ F : ℝ → ℝ,
      AbsolutelyContinuousOnInterval F 0 A ∧
      F =ᵐ[volume.restrict (Ioo 0 A)] (fun x => f (point n (x, y))) ∧
      ∀ᵐ x ∂volume.restrict (Ioo 0 A), HasDerivAt F (axial n (G (point n (x, y)))) x := by
  filter_upwards [weak_pair_sections hA ho hb hc hn hf] with y hy
  exact RealLine.exists_ac_representative hA hy

end HotSpots.Cylinder
