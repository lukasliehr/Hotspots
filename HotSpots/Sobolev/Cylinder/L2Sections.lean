import HotSpots.Sobolev.Cylinder.NonnegativeL1Limit

/-! L2 sections and subsequences of section errors on genuine product
measures. No assertion is made about an exceptional chosen fiber. -/

noncomputable section
set_option autoImplicit false
open MeasureTheory Filter
open scoped Topology

namespace HotSpots.L2Sections

variable {α β E : Type*} [MeasurableSpace α] [MeasurableSpace β]
  {μ : Measure α} {ν : Measure β} [SFinite μ] [SFinite ν] [NormedAddCommGroup E]

theorem memLp_left_ae {f : α × β → E} (hf : MemLp f 2 (μ.prod ν)) :
    ∀ᵐ y ∂ν, MemLp (fun x => f (x, y)) 2 μ := by
  filter_upwards [hf.1.prodMk_right, hf.norm.integrable_sq.prod_left_ae] with y hy hi
  exact (memLp_two_iff_integrable_sq_norm hy).mpr hi

theorem integral_sq_left_integrable {f : α × β → E} (hf : MemLp f 2 (μ.prod ν)) :
    Integrable (fun y => ∫ x, ‖f (x, y)‖ ^ 2 ∂μ) ν :=
  hf.norm.integrable_sq.integral_prod_right

theorem integral_sq_left_eq {f : α × β → E} (hf : MemLp f 2 (μ.prod ν)) :
    (∫ y, ∫ x, ‖f (x, y)‖ ^ 2 ∂μ ∂ν) = ∫ z, ‖f z‖ ^ 2 ∂μ.prod ν :=
  (integral_prod_symm _ hf.norm.integrable_sq).symm

theorem exists_subsequence_section_error {f : ℕ → α × β → E} {g : α × β → E}
    (hf : ∀ n, MemLp (f n) 2 (μ.prod ν)) (hg : MemLp g 2 (μ.prod ν))
    (ht : Tendsto (fun n => ∫ z, ‖f n z - g z‖ ^ 2 ∂μ.prod ν) atTop (𝓝 0)) :
    ∃ ns : ℕ → ℕ, StrictMono ns ∧ ∀ᵐ y ∂ν,
      Tendsto (fun n => ∫ x, ‖f (ns n) (x, y) - g (x, y)‖ ^ 2 ∂μ) atTop (𝓝 0) := by
  apply exists_subsequence_ae_of_nonnegative_integral
    (fun n => integral_sq_left_integrable ((hf n).sub hg))
    (fun _ => Eventually.of_forall fun _ => integral_nonneg fun _ => sq_nonneg _)
  convert ht using 1
  funext n
  exact integral_sq_left_eq ((hf n).sub hg)

theorem exists_subsequence_pair_errors {F : Type*} [NormedAddCommGroup F]
    {f : ℕ → α × β → E} {g : α × β → E} {G : ℕ → α × β → F} {H : α × β → F}
    (hf : ∀ n, MemLp (f n) 2 (μ.prod ν)) (hg : MemLp g 2 (μ.prod ν))
    (hG : ∀ n, MemLp (G n) 2 (μ.prod ν)) (hH : MemLp H 2 (μ.prod ν))
    (ht : Tendsto (fun n => ∫ z, ‖f n z - g z‖ ^ 2 ∂μ.prod ν) atTop (𝓝 0))
    (hT : Tendsto (fun n => ∫ z, ‖G n z - H z‖ ^ 2 ∂μ.prod ν) atTop (𝓝 0)) :
    ∃ ns : ℕ → ℕ, StrictMono ns ∧ ∀ᵐ y ∂ν,
      Tendsto (fun n => ∫ x, ‖f (ns n) (x, y) - g (x, y)‖ ^ 2 ∂μ) atTop (𝓝 0) ∧
      Tendsto (fun n => ∫ x, ‖G (ns n) (x, y) - H (x, y)‖ ^ 2 ∂μ) atTop (𝓝 0) := by
  obtain ⟨ns, hns, hs⟩ := exists_subsequence_section_error hf hg ht
  obtain ⟨ms, hms, hS⟩ := exists_subsequence_section_error (fun n => hG (ns n)) hH
    (hT.comp hns.tendsto_atTop)
  refine ⟨ns ∘ ms, hns.comp hms, ?_⟩
  filter_upwards [hs, hS] with y hy hY
  exact ⟨hy.comp hms.tendsto_atTop, hY⟩

end HotSpots.L2Sections
