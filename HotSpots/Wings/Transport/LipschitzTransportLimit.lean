import HotSpots.Wings.Transport.TransportLimit
import HotSpots.Sobolev.Approximation.LipschitzWeakGradient

/-! Uniformly Lipschitz limits of the actual compact-test stiff equations.
The gradient bound and the limiting Sobolev pair follow from Lipschitz
regularity; finitely many exceptional parameters are discarded. -/

noncomputable section
set_option autoImplicit false
open MeasureTheory Set Filter Metric
open scoped Topology NNReal

namespace HotSpots.LipschitzAnalysis

theorem weak_gradient_norm_le {d : ℕ} {D : Set (Space d)}
    (ho : IsOpen D) (hb : Bornology.IsBounded D)
    {f : Space d → ℝ} {G : Space d → Space d} {L : ℝ≥0}
    (hf : HasH1Gradient D f G) (hLip : LipschitzOnWith L f D) :
    ∀ᵐ x ∂volume.restrict D, ‖G x‖ ≤ (L : ℝ) := by
  have heq := hf.unique (hasH1Gradient_of_lipschitzOn_bounded ho hb hLip) ho
  filter_upwards [heq, ae_restrict_mem ho.measurableSet] with x hx hxD
  rw [hx]
  exact norm_gradient_le_on ho hLip hxD

theorem uniform_weak_gradient_bound {d : ℕ} {D : Set (Space d)}
    (ho : IsOpen D) (hb : Bornology.IsBounded D)
    {I : Type*} {f : I → Space d → ℝ} {G : I → Space d → Space d} {L : ℝ≥0}
    (hf : ∀ i, HasH1Gradient D (f i) (G i))
    (hLip : ∀ i, LipschitzOnWith L (f i) D) :
    ∃ A : ℝ, ∀ i, ‖(hf i).2.1.toLp (G i)‖ ≤ A := by
  letI : IsFiniteMeasure (volume.restrict D) :=
    ⟨by simpa using hb.measure_lt_top (μ := volume)⟩
  have hconst : MemLp (fun _ : Space d => (L : ℝ)) 2 (volume.restrict D) :=
    memLp_const (L : ℝ)
  refine ⟨‖hconst.toLp (fun _ : Space d => (L : ℝ))‖, fun i => ?_⟩
  apply Lp.norm_le_norm_of_ae_le
  filter_upwards [(hf i).2.1.coeFn_toLp, hconst.coeFn_toLp,
    weak_gradient_norm_le ho hb (hf i) (hLip i)] with x hx hc hbound
  rw [hx, hc, Real.norm_of_nonneg L.coe_nonneg]
  exact hbound

theorem lipschitzOn_of_tendstoUniformlyOn {X I : Type*} [PseudoMetricSpace X]
    {l : Filter I} [l.NeBot] {D : Set X} {f : I → X → ℝ} {F : X → ℝ}
    {L : ℝ≥0} (hlim : TendstoUniformlyOn f F l D)
    (hLip : ∀ᶠ i in l, LipschitzOnWith L (f i) D) :
    LipschitzOnWith L F D := by
  apply LipschitzOnWith.of_dist_le_mul
  intro x hx y hy
  apply le_of_tendsto ((hlim.tendsto_at hx).dist (hlim.tendsto_at hy))
  exact hLip.mono fun i hi => hi.dist_le_mul x hx y hy

end HotSpots.LipschitzAnalysis

namespace HotSpots.WeakTransport

theorem transport_of_eventually_lipschitz_compact_equations
    {d : ℕ} {D : Set (Space d)}
    (hd : 0 < d) (ho : IsOpen D) (hb : Bornology.IsBounded D)
    (hc : Convex ℝ D) (hn : D.Nonempty)
    {Psi : Space d → ℝ} {C M : ℝ}
    (hPsi : ContDiffOn ℝ 1 Psi D)
    (hPsib : ∀ᵐ x ∂volume.restrict D, ‖Psi x‖ ≤ C)
    (hgradPsib : ∀ᵐ x ∂volume.restrict D, ‖gradient Psi x‖ ≤ M)
    {ell lambda : ℕ → ℝ} {lambda0 : ℝ}
    (hell : Tendsto ell atTop atTop)
    (hlambda : Tendsto lambda atTop (𝓝 lambda0))
    {u : ℕ → Space d → ℝ} {G : ℕ → Space d → Space d}
    {F : Space d → ℝ} {L : ℝ≥0}
    (huniform : TendstoUniformlyOn u F atTop D)
    (hgood : ∀ᶠ j : ℕ in atTop,
      HasH1Gradient D (u j) (G j) ∧ LipschitzOnWith L (u j) D ∧
      ∀ (v : Space d → ℝ) (Q : Space d → Space d),
        HasH1Gradient D v Q → HasCompactSupport v → tsupport v ⊆ D →
        (∫ x in D, Real.exp (-ell j * Psi x) * inner ℝ (G j x) (Q x)) =
          lambda j * ∫ x in D, Real.exp (-ell j * Psi x) * u j x * v x) :
    HasH1Gradient D F (gradient F) ∧
      ∀ᵐ x ∂volume.restrict D, inner ℝ (gradient Psi x) (gradient F x) = 0 := by
  have hFLip := LipschitzAnalysis.lipschitzOn_of_tendstoUniformlyOn huniform
    (hgood.mono fun _ hj => hj.2.1)
  have hF := LipschitzAnalysis.hasH1Gradient_of_lipschitzOn_bounded ho hb hFLip
  refine ⟨hF, ?_⟩
  obtain ⟨N, hN⟩ := eventually_atTop.mp hgood
  have hshift : Tendsto (fun j : ℕ => j + N) atTop atTop := tendsto_add_atTop_nat N
  have hu : ∀ j : ℕ, HasH1Gradient D (u (j + N)) (G (j + N)) :=
    fun j => (hN (j + N) (Nat.le_add_left N j)).1
  have hLip : ∀ j : ℕ, LipschitzOnWith L (u (j + N)) D :=
    fun j => (hN (j + N) (Nat.le_add_left N j)).2.1
  have hlim : TendstoUniformlyOn (fun j => u (j + N)) F atTop D := by
    apply Metric.tendstoUniformlyOn_iff.mpr
    intro ε hε
    exact hshift.eventually (Metric.tendstoUniformlyOn_iff.mp huniform ε hε)
  apply transport_of_stiff_compact_equations_c1 hd ho hb hc hn hPsi hPsib
    hgradPsib (hell.comp hshift) (hlambda.comp hshift) hu hF hlim
    (LipschitzAnalysis.uniform_weak_gradient_bound ho hb hu hLip)
  exact fun j => (hN (j + N) (Nat.le_add_left N j)).2.2

end HotSpots.WeakTransport
