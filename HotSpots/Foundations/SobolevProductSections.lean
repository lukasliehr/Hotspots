import HotSpots.Foundations.L2Sections
import HotSpots.Foundations.SobolevLimit

/-! A full Euclidean weak gradient passes to almost every product section
when a genuine smooth approximation is available. -/
noncomputable section
set_option autoImplicit false
open MeasureTheory Set Filter
open scoped Topology

namespace HotSpots.Sobolev
theorem hasH1Gradient_sections_of_approximation {d : ℕ} {β : Type*} [MeasurableSpace β]
    {ν : Measure β} [SFinite ν] {D : Set (Space d)}
    {f : ℕ → Space d × β → ℝ} {G : ℕ → Space d × β → Space d}
    {g : Space d × β → ℝ} {H : Space d × β → Space d}
    (hf : ∀ n, MemLp (f n) 2 ((volume.restrict D).prod ν))
    (hg : MemLp g 2 ((volume.restrict D).prod ν))
    (hG : ∀ n, MemLp (G n) 2 ((volume.restrict D).prod ν))
    (hH : MemLp H 2 ((volume.restrict D).prod ν))
    (hseq : ∀ n, ∀ᵐ y ∂ν, HasH1Gradient D (fun x => f n (x, y)) (fun x => G n (x, y)))
    (ht : Tendsto (fun n => ∫ z, ‖f n z - g z‖ ^ 2 ∂(volume.restrict D).prod ν) atTop (𝓝 0))
    (hT : Tendsto (fun n => ∫ z, ‖G n z - H z‖ ^ 2 ∂(volume.restrict D).prod ν) atTop (𝓝 0)) :
    ∀ᵐ y ∂ν, HasH1Gradient D (fun x => g (x, y)) (fun x => H (x, y)) := by
  obtain ⟨ns, _, hae⟩ := L2Sections.exists_subsequence_pair_errors hf hg hG hH ht hT
  filter_upwards [hae, L2Sections.memLp_left_ae hg, L2Sections.memLp_left_ae hH,
    ae_all_iff.mpr hseq] with y hy hgy hHy hsy
  exact hasH1Gradient_of_integral_tendsto (l := atTop)
    (fun n => hsy (ns n)) hgy hHy hy.1 hy.2

end HotSpots.Sobolev
