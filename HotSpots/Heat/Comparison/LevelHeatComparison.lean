import HotSpots.Heat.Gradient.ParabolicStrictification

/-! A two-point maximum principle on ordered level sets. Comparing the values
directly uses only continuity at the starting time, not convergence of gradients. -/

noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 800000
open Set Filter Laplacian
open scoped Topology ContDiff

namespace HotSpots.ConvexExhaustion
variable {d : ℕ} {q f : Space d → ℝ} {c : ℝ} {x : Space d}

theorem boundary_local_max_normal_nonneg
    (hq : DifferentiableAt ℝ q x) (hx : q x = c) (hg : gradient q x ≠ 0)
    (hf : DifferentiableAt ℝ f x)
    (hm : ∀ᶠ y in 𝓝 x, q y < c → f y ≤ f x) :
    0 ≤ inner ℝ (gradient f x) (NormalCoordinates.unitNormal (gradient q x)) := by
  let v := NormalCoordinates.unitNormal (gradient q x)
  have hp : HasDerivAt (fun t : ℝ => x - t • v) (-v) 0 := by
    simpa using ((hasDerivAt_id (0 : ℝ)).smul_const v).const_sub x
  have hf' : HasFDerivAt f (fderiv ℝ f x) (x - (0 : ℝ) • v) := by
    simpa using hf.hasFDerivAt
  have htend : Tendsto (fun t : ℝ => x - t • v) (𝓝[>] 0) (𝓝 x) := by
    simpa using hp.continuousAt.tendsto.mono_left nhdsWithin_le_nhds
  have hmax : ∀ᶠ t in 𝓝[>] (0 : ℝ), f (x - t • v) ≤ f (x - (0 : ℝ) • v) := by
    filter_upwards [htend.eventually hm, inward_normal_inside hq hx hg] with t ht hi
    simpa using ht hi
  have ht := ScalarExtremum.right_max_derivative_nonpos
    (hf'.comp_hasDerivAt 0 hp).hasDerivWithinAt hmax
  rw [map_neg, ← inner_gradient_left] at ht
  dsimp [v] at ht
  linarith

end HotSpots.ConvexExhaustion

namespace HotSpots.ClassicalPDE
variable {d : ℕ}

theorem level_heat_comparison
    {q : Space d → ℝ} {c s T B r : ℝ} {a : Space d}
    {H Ht : ℝ → Space d → ℝ}
    (hq : ContDiff ℝ ∞ q) (hc : ConvexOn ℝ univ q)
    (hK : IsCompact {x | q x ≤ c})
    (hg : ∀ x, q x = c → gradient q x ≠ 0) (hr : 0 < r)
    (hinner : Metric.ball a r ⊆ {x | q x < c})
    (hH : CylinderRegularity H Ht s T {x | q x ≤ c})
    (hpde : ∀ t ∈ Ioc s T, ∀ x, q x < c → Ht t x = (Δ (H t)) x)
    (hboundary : ∀ t ∈ Ioc s T, ∀ x, q x = c →
      inner ℝ (gradient (H t) x) (NormalCoordinates.unitNormal (gradient q x)) = 0)
    (hlevel : ∀ t ∈ Icc s T, ∀ x, q x ≤ c → ∀ y, q y ≤ c →
      q x = q y → H t x = H t y)
    (hB : 0 ≤ B)
    (hstart : ∀ x, q x ≤ c → ∀ y, q y ≤ c → q x ≤ q y → H s x - H s y ≤ B) :
    ∀ t ∈ Icc s T, ∀ x, q x ≤ c → ∀ y, q y ≤ c →
      q x ≤ q y → H t x - H t y ≤ B := by
  let K : Set (Space d) := {x | q x ≤ c}
  let Ω : Set (Space d × Space d) := (K ×ˢ K) ∩ {p | q p.1 ≤ q p.2}
  have hΩ : IsCompact Ω := (hK.prod hK).inter_right
    (isClosed_le (hq.continuous.comp continuous_fst) (hq.continuous.comp continuous_snd))
  let C : ℝ := 2 * d + 1
  have hC : 0 ≤ C := by dsimp [C]; positivity
  have hneg : CylinderRegularity (fun t x => -H t x) (fun t x => -Ht t x) s T K := by
    exact ⟨hH.continuous.neg, fun t ht x hx => (hH.space t ht x hx).neg,
      fun t ht x hx => (hH.time t ht x hx).neg⟩
  have heps : ∀ ε : ℝ, 0 < ε → ∀ t ∈ Icc s T, ∀ p ∈ Ω,
      strictify H a s C ε t p.1 + strictify (fun t x => -H t x) a s C ε t p.2 ≤ B := by
    intro ε hε t ht p hp
    let A := strictify H a s C ε
    let N := strictify (fun t x => -H t x) a s C ε
    let Z : ℝ × (Space d × Space d) → ℝ := fun v => A v.1 v.2.1 + N v.1 v.2.2
    have hA := strictify_regular hH a C ε
    have hN := strictify_regular hneg a C ε
    have hZ : ContinuousOn Z (Icc s T ×ˢ Ω) := by
      exact (hA.continuous.comp
        (continuous_fst.prodMk (continuous_fst.comp continuous_snd)).continuousOn
        (fun v hv => ⟨hv.1, hv.2.1.1⟩)).add
        (hN.continuous.comp
          (continuous_fst.prodMk (continuous_snd.comp continuous_snd)).continuousOn
          (fun v hv => ⟨hv.1, hv.2.1.2⟩))
    by_contra! hbad
    obtain ⟨v, hv, hm⟩ := (isCompact_Icc.prod hΩ).exists_isMaxOn ⟨(t, p), ht, hp⟩ hZ
    have hlarge : B < Z v := hbad.trans_le (hm (show (t, p) ∈ Icc s T ×ˢ Ω from ⟨ht, hp⟩))
    have hbar (τ : ℝ) (hτ : s ≤ τ) (z : Space d) : 0 ≤ ε * barrier a s C τ z := by
      exact mul_nonneg hε.le (add_nonneg (sq_nonneg _) (mul_nonneg hC (sub_nonneg.mpr hτ)))
    have htime : v.1 ∈ Ioc s T := by
      refine ⟨lt_of_le_of_ne hv.1.1 ?_, hv.1.2⟩
      intro he
      have hs := hstart v.2.1 hv.2.1.1 v.2.2 hv.2.1.2 hv.2.2
      have hbx := hbar s le_rfl v.2.1
      have hby := hbar s le_rfl v.2.2
      dsimp [Z, A, N, strictify] at hlarge
      rw [← he] at hlarge
      linarith
    have hsep : q v.2.1 < q v.2.2 := by
      refine lt_of_le_of_ne hv.2.2 ?_
      intro he
      have heq := hlevel v.1 hv.1 v.2.1 hv.2.1.1 v.2.2 hv.2.1.2 he
      have hbx := hbar v.1 hv.1.1 v.2.1
      have hby := hbar v.1 hv.1.1 v.2.2
      dsimp [Z, A, N, strictify] at hlarge
      linarith
    have hlocalN : ∀ᶠ y in 𝓝 v.2.2, q y < c → N v.1 y ≤ N v.1 v.2.2 := by
      filter_upwards [hq.continuous.continuousAt.eventually (lt_mem_nhds hsep)] with y hy hcy
      have hm' := hm (show (v.1, (v.2.1, y)) ∈ Icc s T ×ˢ Ω from
        ⟨hv.1, ⟨hv.2.1.1, hcy.le⟩, hy.le⟩)
      dsimp [Z] at hm'
      linarith
    have hyn : q v.2.2 < c := by
      by_contra! hy
      have hyc : q v.2.2 = c := le_antisymm hv.2.1.2 hy
      have hmnorm := ConvexExhaustion.boundary_local_max_normal_nonneg
        ((hq.differentiable (by simp)) v.2.2) hyc (hg _ hyc)
        ((hN.space v.1 hv.1 v.2.2 hv.2.1.2).differentiableAt (by norm_num)) hlocalN
      have hninner := ConvexExhaustion.normal_inner_ball hc (hq.differentiable (by simp))
        hyc (hg _ hyc) hr hinner
      have hng : gradient (fun x => -H v.1 x) v.2.2 = -gradient (H v.1) v.2.2 := by
        simp only [gradient, fderiv_fun_neg, map_neg]
      have hnzero : inner ℝ (gradient (fun x => -H v.1 x) v.2.2)
          (NormalCoordinates.unitNormal (gradient q v.2.2)) ≤ 0 := by
        rw [hng, inner_neg_left, hboundary v.1 htime v.2.2 hyc, neg_zero]
      exact (not_lt_of_ge hmnorm) (strictify_normal hε hr
        ((hneg.space v.1 hv.1 v.2.2 hv.2.1.2).differentiableAt (by norm_num)) hninner hnzero)
    have hxlocal : IsLocalMax (A v.1) v.2.1 := by
      filter_upwards [hq.continuous.continuousAt.eventually (gt_mem_nhds hsep)] with x hx
      have hm' := hm (show (v.1, (x, v.2.2)) ∈ Icc s T ×ˢ Ω from
        ⟨hv.1, ⟨hx.le.trans hv.2.1.2, hv.2.1.2⟩, hx.le⟩)
      dsimp [Z] at hm'
      linarith
    have hylocal : IsLocalMax (N v.1) v.2.2 := by
      filter_upwards [hlocalN, hq.continuous.continuousAt.eventually (gt_mem_nhds hyn)] with y hy hcy
      exact hy hcy
    have hlx := maximum_laplacian_nonpos hxlocal (hA.space v.1 hv.1 v.2.1 hv.2.1.1)
    have hly := maximum_laplacian_nonpos hylocal (hN.space v.1 hv.1 v.2.2 hv.2.1.2)
    have hi : Icc s T ∈ 𝓝[<] v.1 := by
      filter_upwards [nhdsWithin_le_nhds (lt_mem_nhds htime.1), self_mem_nhdsWithin] with τ hτ hτv
      exact ⟨hτ.le, hτv.le.trans htime.2⟩
    have hdt := ((hA.time v.1 hv.1 v.2.1 hv.2.1.1).add
      (hN.time v.1 hv.1 v.2.2 hv.2.1.2)).mono_of_mem_nhdsWithin hi
    have htmax : ∀ᶠ τ in 𝓝[<] v.1, A τ v.2.1 + N τ v.2.2 ≤ A v.1 v.2.1 + N v.1 v.2.2 := by
      filter_upwards [hi] with τ hτ
      exact hm (show (τ, v.2) ∈ Icc s T ×ˢ Ω from ⟨hτ, hv.2⟩)
    have htpos := ScalarExtremum.left_max_derivative_nonneg hdt htmax
    dsimp [A] at hlx
    dsimp [N] at hly
    rw [strictify_laplacian (hH.space v.1 hv.1 v.2.1 hv.2.1.1)] at hlx
    rw [strictify_laplacian (hneg.space v.1 hv.1 v.2.2 hv.2.1.2)] at hly
    change (Δ (-H v.1)) v.2.2 - ε * (2 * d) ≤ 0 at hly
    rw [InnerProductSpace.laplacian_neg, Pi.neg_apply] at hly
    rw [hpde v.1 htime v.2.1 (hsep.trans hyn), hpde v.1 htime v.2.2 hyn] at htpos
    dsimp [C] at htpos
    linarith
  intro t ht x hx y hy hxy
  have hlim : Tendsto (fun ε : ℝ =>
      strictify H a s C ε t x + strictify (fun t x => -H t x) a s C ε t y)
      (𝓝[>] 0) (𝓝 (H t x - H t y)) := by
    have he : Tendsto (fun ε : ℝ => ε) (𝓝[>] 0) (𝓝 0) := nhdsWithin_le_nhds
    simpa only [strictify, zero_mul, sub_zero, sub_eq_add_neg, neg_zero, add_zero] using
      ((tendsto_const_nhds (x := H t x)).sub (he.mul_const (barrier a s C t x))).add
        ((tendsto_const_nhds (x := -H t y)).sub (he.mul_const (barrier a s C t y)))
  apply le_of_tendsto hlim
  filter_upwards [self_mem_nhdsWithin] with ε hε
  exact heps ε hε t ht (x, y) ⟨⟨hx, hy⟩, hxy⟩

end HotSpots.ClassicalPDE
