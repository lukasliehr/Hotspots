import HotSpots.Sobolev.Interval.RealWeakDerivative
import HotSpots.Sobolev.Cylinder.L2Sections

/-! Closedness of the real weak-derivative graph and its application to
almost-everywhere sections of product L2 approximations. -/

noncomputable section
set_option autoImplicit false
open MeasureTheory Set Filter
open scoped Topology

namespace HotSpots.Interval

open RealLine

theorem hasWeakDerivative_of_integral_tendsto {K : Set ℝ} {ι : Type*}
    {l : Filter ι} [NeBot l] {f G : ι → ℝ → ℝ} {g H : ℝ → ℝ}
    (hseq : ∀ n, HasWeakDerivative K (f n) (G n))
    (hg : MemLp g 2 (volume.restrict K)) (hH : MemLp H 2 (volume.restrict K))
    (ht : Tendsto (fun n => ∫ x in K, ‖f n x - g x‖ ^ 2) l (𝓝 0))
    (hT : Tendsto (fun n => ∫ x in K, ‖G n x - H x‖ ^ 2) l (𝓝 0)) :
    HasWeakDerivative K g H := by
  apply weakDerivative_iff_gradient.mpr
  apply Sobolev.hasH1Gradient_of_integral_tendsto (l := l)
    (fun n => weakDerivative_iff_gradient.mp (hseq n))
    (memLp_coordinate.mpr hg) (memLp_point.mpr (memLp_coordinate.mpr hH))
  · have he (n : ι) :
        (∫ x in coordinate ⁻¹' K, ‖f n (coordinate x) - g (coordinate x)‖ ^ 2) =
          ∫ x in K, ‖f n x - g x‖ ^ 2 := integral_coordinate K (fun x => ‖f n x - g x‖ ^ 2)
    simpa only [Function.comp_def, he] using ht
  · have he (n : ι) :
        (∫ x in coordinate ⁻¹' K, ‖point (G n (coordinate x)) - point (H (coordinate x))‖ ^ 2) =
          ∫ x in K, ‖G n x - H x‖ ^ 2 := by
      simp only [← map_sub, norm_point]
      exact integral_coordinate K (fun x => ‖G n x - H x‖ ^ 2)
    simpa only [Function.comp_def, he] using hT

theorem hasWeakDerivative_sections_of_approximation {β : Type*} [MeasurableSpace β]
    {ν : Measure β} [SFinite ν] {K : Set ℝ}
    {f G : ℕ → ℝ × β → ℝ} {g H : ℝ × β → ℝ}
    (hf : ∀ n, MemLp (f n) 2 ((volume.restrict K).prod ν))
    (hg : MemLp g 2 ((volume.restrict K).prod ν))
    (hG : ∀ n, MemLp (G n) 2 ((volume.restrict K).prod ν))
    (hH : MemLp H 2 ((volume.restrict K).prod ν))
    (hseq : ∀ n, ∀ᵐ y ∂ν, HasWeakDerivative K (fun x => f n (x, y)) (fun x => G n (x, y)))
    (ht : Tendsto (fun n => ∫ z, ‖f n z - g z‖ ^ 2 ∂(volume.restrict K).prod ν) atTop (𝓝 0))
    (hT : Tendsto (fun n => ∫ z, ‖G n z - H z‖ ^ 2 ∂(volume.restrict K).prod ν) atTop (𝓝 0)) :
    ∀ᵐ y ∂ν, HasWeakDerivative K (fun x => g (x, y)) (fun x => H (x, y)) := by
  obtain ⟨ns, _, hae⟩ := L2Sections.exists_subsequence_pair_errors hf hg hG hH ht hT
  filter_upwards [hae, L2Sections.memLp_left_ae hg, L2Sections.memLp_left_ae hH,
    ae_all_iff.mpr hseq] with y hy hgy hHy hsy
  exact hasWeakDerivative_of_integral_tendsto (fun n => hsy (ns n)) hgy hHy hy.1 hy.2

end HotSpots.Interval
