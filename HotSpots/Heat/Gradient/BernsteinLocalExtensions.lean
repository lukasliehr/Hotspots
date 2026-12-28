import HotSpots.Heat.Gradient.SmoothNeumannBernstein

/-! The gradient estimate also permits a different smooth extension on each
positive strip. Agreement on the closed domain identifies their gradients. -/

noncomputable section
set_option autoImplicit false
open Set Filter
open scoped Topology ContDiff

namespace HotSpots.ClassicalPDE
variable {d : ℕ}

theorem gradient_eq_of_closed_domain_eq {D : Set (Space d)} {f g : Space d → ℝ} {x : Space d}
    (ho : IsOpen D) (hc : Convex ℝ D) (hn : D.Nonempty) (hx : x ∈ closure D)
    (hf : DifferentiableAt ℝ f x) (hg : DifferentiableAt ℝ g x)
    (he : EqOn f g (closure D)) : gradient f x = gradient g x := by
  have hu := uniqueDiffWithinAt_convex hc (by rwa [ho.interior_eq]) hx
  have hh := fderivWithin_congr (𝕜 := ℝ) (he.mono subset_closure) (he hx)
  rw [hf.fderivWithin hu, hg.fderivWithin hu] at hh
  simp only [gradient, hh]

theorem bernstein_of_local_extensions {q U f : Space d → ℝ} {c M t : ℝ} {x : Space d}
    {O : Set (Space d)} (hq : ContDiff ℝ ∞ q) (hc : ConvexOn ℝ univ q)
    (hb : Bornology.IsBounded {x | q x < c}) (hn : ({x | q x < c} : Set (Space d)).Nonempty)
    (hg : ∀ x, q x = c → gradient q x ≠ 0)
    (hO : IsOpen O) (hU : ContDiffOn ℝ ∞ U O) (hUc : ConvexOn ℝ O U)
    (hDO : {x | q x ≤ c} ⊆ O) (ht : 0 < t) (hx : q x ≤ c) (hf : DifferentiableAt ℝ f x)
    (hExt : ∀ s, 0 < s → s < t → ∃ (J : Set ℝ) (F : ℝ × Space d → ℝ),
      IsOpen J ∧ Icc s t ⊆ J ∧ SmoothNeumannOn q c U F M J ∧
      EqOn (spatialSlice F t) f (closure {x | q x < c})) :
    ‖gradient f x‖ ≤ M / Real.sqrt (2 * t) := by
  obtain ⟨a, ha⟩ := hn
  have hcl := ConvexExhaustion.sublevel_closure_of_point hq.continuous hc ha
  have hxcl : x ∈ closure {x | q x < c} := by rw [hcl]; exact hx
  have hopen : IsOpen {x | q x < c} := isOpen_lt hq.continuous continuous_const
  have hconv : Convex ℝ {x | q x < c} := by
    simpa only [mem_univ, true_and] using hc.convex_lt c
  have hstrip : ∀ s, 0 < s → s < t → (t - s) * ‖gradient f x‖ ^ 2 ≤ M ^ 2 / 2 := by
    intro s hs hst
    obtain ⟨J, F, hJ, hIJ, hF, he⟩ := hExt s hs hst
    have hbound := bernstein_strip_bound_on hq hc hb ⟨a, ha⟩ hg hO hU hUc hDO hJ hF hIJ hst.le hx
    have hEq : gradient (spatialSlice F t) x = gradient f x :=
      gradient_eq_of_closed_domain_eq hopen hconv ⟨a, ha⟩ hxcl
        ((spatialSlice_contDiffAt (hF.regular t (hIJ ⟨hst.le, le_rfl⟩) x hx)).differentiableAt (by norm_num)) hf he
    rwa [hEq] at hbound
  have hevent : ∀ᶠ s : ℝ in 𝓝[>] 0, (t - s) * ‖gradient f x‖ ^ 2 ≤ M ^ 2 / 2 := by
    filter_upwards [self_mem_nhdsWithin, nhdsWithin_le_nhds (gt_mem_nhds ht)] with s hs hst
    exact hstrip s hs hst
  have hlimit : Tendsto (fun s : ℝ => (t - s) * ‖gradient f x‖ ^ 2)
      (𝓝[>] 0) (𝓝 (t * ‖gradient f x‖ ^ 2)) := by
    have hi : Tendsto (fun s : ℝ => s) (𝓝[>] 0) (𝓝 0) := nhdsWithin_le_nhds
    simpa only [sub_zero] using ((tendsto_const_nhds (x := t)).sub hi).mul_const (‖gradient f x‖ ^ 2)
  have henergy := le_of_tendsto hlimit hevent
  obtain ⟨J, F, _, hIJ, hF, _⟩ := hExt (t / 2) (by linarith) (by linarith)
  have hM : 0 ≤ M := (abs_nonneg _).trans (hF.bound t (hIJ ⟨by linarith, le_rfl⟩) x hx)
  have hroot : 0 < Real.sqrt (2 * t) := Real.sqrt_pos.mpr (by linarith)
  apply (le_div_iff₀ hroot).mpr
  apply (sq_le_sq₀ (mul_nonneg (norm_nonneg _) hroot.le) hM).mp
  rw [mul_pow, Real.sq_sqrt (by linarith : 0 ≤ 2 * t)]
  nlinarith

end HotSpots.ClassicalPDE
