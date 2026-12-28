import HotSpots.Wings.Transport.ActualWingTransport

/-! A countable exhaustion promotes the eventual pure-wing transport
equations to the whole open positive wing. -/

noncomputable section
set_option autoImplicit false
open MeasureTheory Set Filter Metric
open scoped Topology NNReal

namespace HotSpots.Wing
open WeightedSobolev

theorem slab_eq_iUnion_separated {n : ℕ} (a b R : ℝ) :
    Cylinder.slab a b (ball (0 : Space n) R) =
      ⋃ k : ℕ, Cylinder.slab (a + 1 / ((k : ℝ) + 1)) b (ball (0 : Space n) R) := by
  ext x
  constructor
  · intro hx
    obtain ⟨k, hk⟩ := exists_nat_one_div_lt (sub_pos.mpr hx.1.1)
    apply mem_iUnion.mpr
    exact ⟨k, ⟨⟨by linarith, hx.1.2⟩, hx.2⟩⟩
  · intro hx
    obtain ⟨k, hk⟩ := mem_iUnion.mp hx
    have hpos : 0 < 1 / ((k : ℝ) + 1) := by positivity
    exact ⟨⟨by linarith [hk.1.1], hk.1.2⟩, hk.2⟩

theorem normalized_subsequence_transport
    {n : ℕ} {c m : ℝ} (hc : 0 ≤ c) (hm : 0 < m)
    (hM : ∀ y : Space n, ‖y‖ ≤ 3 * Real.sqrt n → 4 * excessSum c y ≤ m ^ 2)
    (hn : 0 < n) {E : Space (n + 1) → ℝ} {K : ℝ≥0} (hE : LipschitzWith K E)
    (he : ∀ z, E (Cylinder.reflection n z) = E z)
    {ell lambda M : ℕ → ℝ} {lambda0 : ℝ}
    (hEll : Tendsto ell atTop atTop) (hLambda : Tendsto lambda atTop (𝓝 lambda0))
    (F : ∀ j, graph (weight hc hm hM hn hE (ell j)))
    {f : ℕ → Space (n + 1) → ℝ} {phi : Space (n + 1) → ℝ} {L : ℝ≥0}
    (hlim : TendstoUniformlyOn (fun j q => f j q / M j) phi atTop
      (closure (domain n m)))
    (hgood : ∀ᶠ j : ℕ in atTop,
      IsFormEigenfunction (weight hc hm hM hn hE (ell j)) (lambda j) (F j) ∧
      scalarMap (weight hc hm hM hn hE (ell j)) (F j)
        =ᵐ[(weight hc hm hM hn hE (ell j)).measure] f j ∧
      HasH1Gradient (domain n m) (fun q => f j q / M j)
        (fun q => (M j)⁻¹ • gradientMap (weight hc hm hM hn hE (ell j)) (F j) q) ∧
      LipschitzOnWith L (fun q => f j q / M j) (closure (domain n m))) :
    LipschitzOnWith L phi (closure (domain n m)) ∧
      ∀ᵐ q ∂volume.restrict
        (Cylinder.slab 4 (4 + length m) (ball (0 : Space n) (2 * Real.sqrt n))),
        Cylinder.axial n (gradient phi q) +
          ((Cylinder.axial n q - 4) / m ^ 2) *
            (inner ℝ (gradient (excessSum c) (Cylinder.transverse n q))
              (Cylinder.transverse n (gradient phi q)) /
                radial c m (Cylinder.transverse n q)) = 0 := by
  refine ⟨LipschitzAnalysis.lipschitzOn_of_tendstoUniformlyOn hlim
    (hgood.mono fun _ hj => hj.2.2.2), ?_⟩
  rw [slab_eq_iUnion_separated]
  apply (ae_restrict_iUnion_iff _ _).mpr
  intro k
  let D := Cylinder.slab (4 + 1 / ((k : ℝ) + 1)) (4 + length m)
    (ball (0 : Space n) (2 * Real.sqrt n))
  have hε : 0 < 1 / ((k : ℝ) + 1) := by positivity
  by_cases hnD : D.Nonempty
  · have hsub : D ⊆ domain n m := by
      apply Cylinder.slab_mono _ le_rfl
      linarith [length_pos hm]
    apply normalized_subsequence_transport_on hc hm hM hn hE he hEll hLambda F
      hlim hgood (Cylinder.slab_open isOpen_ball) (Cylinder.slab_bounded isBounded_ball)
      (Cylinder.slab_convex (convex_ball _ _)) hnD hsub hε
      (fun q hq => hq.1.1.le)
    intro q hq
    have hy := (closure_slab_coordinates n (4 + 1 / ((k : ℝ) + 1))
      (4 + length m) (2 * Real.sqrt n) hq).2
    have hynorm : ‖Cylinder.transverse n q‖ ≤ 3 * Real.sqrt n := by
      have hy2 := mem_closedBall_zero_iff.mp hy
      change ‖Cylinder.transverse n q‖ ≤ 2 * Real.sqrt n at hy2
      linarith [Real.sqrt_nonneg (n : ℝ)]
    exact lt_of_lt_of_le (by norm_num) (radial_bounds hc hm (hM _ hynorm)).1
  · have hD : D = ∅ := Set.not_nonempty_iff_eq_empty.mp hnD
    change ∀ᵐ q ∂volume.restrict D, _
    simp only [hD, Measure.restrict_empty, ae_zero, Filter.eventually_bot]

end HotSpots.Wing
