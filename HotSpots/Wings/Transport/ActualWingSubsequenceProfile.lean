import HotSpots.Wings.Transport.WingProfileUniqueness

/-! Every uniformly convergent subsequence of the actual normalized wing
family has the prescribed core, reflection, and characteristic values. -/

noncomputable section
set_option autoImplicit false
open MeasureTheory Set Filter Metric
open scoped Topology NNReal

namespace HotSpots.Wing
open WeightedSobolev Cylinder WeakTransport

theorem normalized_subsequence_profile
    {n : ℕ} {c m : ℝ} (hc : 0 ≤ c) (hm : 0 < m)
    (hM : ∀ y : Space n, ‖y‖ ≤ 3 * Real.sqrt n → 4 * excessSum c y ≤ m ^ 2)
    (hn : 0 < n) {E : Space (n + 1) → ℝ} {K : ℝ≥0} (hE : LipschitzWith K E)
    (he : ∀ z, E (reflection n z) = E z)
    {B : ℝ≥0}
    (hb : LipschitzOnWith B
      (fun y : Space n => (radial c m y)⁻¹ • gradient (excessSum c) y)
      (closedBall 0 (2 * Real.sqrt n)))
    (hrad : ∀ y ∈ closedBall (0 : Space n) (2 * Real.sqrt n),
      0 ≤ inner ℝ y ((radial c m y)⁻¹ • gradient (excessSum c) y))
    {ell lambda M : ℕ → ℝ} {lambda0 : ℝ}
    (hEll : Tendsto ell atTop atTop) (hLambda : Tendsto lambda atTop (𝓝 lambda0))
    (F : ∀ j, graph (weight hc hm hM hn hE (ell j)))
    {f : ℕ → Space (n + 1) → ℝ} {phi core : Space (n + 1) → ℝ} {L : ℝ≥0}
    (hlim : TendstoUniformlyOn (fun j q => f j q / M j) phi atTop
      (closure (domain n m)))
    (hcorelim : TendstoUniformlyOn (fun j q => f j q / M j) core atTop
      (closure (CorePotential.core n)))
    (hodd : ∀ᶠ j : ℕ in atTop, ∀ x ∈ closure (domain n m),
      f j (reflection n x) = -f j x)
    (hgood : ∀ᶠ j : ℕ in atTop,
      IsFormEigenfunction (weight hc hm hM hn hE (ell j)) (lambda j) (F j) ∧
      scalarMap (weight hc hm hM hn hE (ell j)) (F j)
        =ᵐ[(weight hc hm hM hn hE (ell j)).measure] f j ∧
      HasH1Gradient (domain n m) (fun q => f j q / M j)
        (fun q => (M j)⁻¹ • gradientMap (weight hc hm hM hn hE (ell j)) (F j) q) ∧
      LipschitzOnWith L (fun q => f j q / M j) (closure (domain n m))) :
    LipschitzOnWith L phi (closure (domain n m)) ∧
      HasProfile m core
        (fun z y => core (point n (4,
          (characteristicFlow (R := ⟨2 * Real.sqrt n, by positivity⟩) hb m (length m)).toFun
            (characteristicTime m z) y))) phi := by
  obtain ⟨hLip, htransport⟩ := normalized_subsequence_transport hc hm hM hn hE he
    hEll hLambda F hlim hgood
  have hcore : EqOn phi core (closure (CorePotential.core n)) := by
    intro x hx
    exact tendsto_nhds_unique
      (hlim.tendsto_at (closure_mono (core_subset_domain hm) hx)) (hcorelim.tendsto_at hx)
  refine ⟨hLip, hcore, ?_, ?_⟩
  · intro x hx
    have heq : (fun j => -(f j x / M j)) =ᶠ[atTop]
        (fun j => f j (reflection n x) / M j) := by
      filter_upwards [hodd] with j hj
      rw [hj x hx, neg_div]
    exact tendsto_nhds_unique
      (hlim.tendsto_at (reflection_maps_closure_domain m hx))
      ((hlim.tendsto_at hx).neg.congr' heq)
  · have hsub : slab 4 (4 + length m) (ball (0 : Space n) (2 * Real.sqrt n)) ⊆
        domain n m := by
      apply slab_mono _ le_rfl
      linarith [length_pos hm]
    have hentry : ∀ y ∈ closedBall (0 : Space n) (2 * Real.sqrt n),
        phi (point n (4, y)) = core (point n (4, y)) := by
      intro y hy
      exact hcore (core_point_mem_closure hn (by norm_num) hy)
    exact right_wing_characteristic_formula
      (R := ⟨2 * Real.sqrt n, by positivity⟩)
      (m := ⟨m, hm.le⟩) (L := ⟨length m, (length_pos hm).le⟩)
      (CoreMarginal.radius_pos hn) (length_pos hm) hm hb hrad
      (entrance_lipschitz hn hm hLip hcore)
      (hLip.mono (closure_mono hsub)) hentry htransport

end HotSpots.Wing
