import HotSpots.Spectrum.Dirichlet.DirichletSubcritical
import HotSpots.Sobolev.Dirichlet.DirichletOrderIdeal
import HotSpots.Sobolev.Dirichlet.ContinuousZeroDirichlet
import HotSpots.Ratio.PositiveGraphEnergy

/-! Weak comparison with the constructed subcritical boundary-one solution. -/
noncomputable section
set_option autoImplicit false
open MeasureTheory Set Filter
namespace HotSpots.Dirichlet
open WeightedSobolev
variable {d : ℕ} {D : Set (Space d)} (W : Weight D) (hd : 0 < d)
  (ho : IsOpen D) (hb : Bornology.IsBounded D) (hc : Convex ℝ D) (hn : D.Nonempty)
  [IsFiniteMeasure (volume.restrict D)]
  (μ : ℝ) (hμ : 0 ≤ μ) (hgap : μ < value W hd ho hb hc hn 0)

theorem subcritical_comparison (f : graph W)
    (hf : ∀ v : space W, energy W f v.val = μ * inner ℝ (scalarMap W f) (scalarMap W v.val))
    (hboundary : positivePart W ho hb hc hn (f - constantOne W) ∈ space W) :
    ∀ᵐ x ∂W.measure, scalarMap W f x ≤ scalarMap W (solution W hd ho hb hc hn μ hμ hgap) x := by
  let u := solution W hd ho hb hc hn μ hμ hgap
  let q := f - u
  have hmem : positivePart W ho hb hc hn q ∈ space W := by
    have he : q = (f - constantOne W) - (solutionZ W hd ho hb hc hn μ hμ hgap).val := by
      dsimp [q, u, solution]
      abel
    rw [he]
    exact positive_sub_mem_space W ho hb hc hn hboundary (solutionZ_nonnegative W hd ho hb hc hn μ hμ hgap)
  let v : space W := ⟨positivePart W ho hb hc hn q, hmem⟩
  have hq : energy W q v.val = μ * inner ℝ (scalarMap W q) (scalarMap W v.val) := by
    have h1 := hf v
    have h2 := solution_variational W hd ho hb hc hn μ hμ hgap v
    change energy W (f - u) v.val = μ * inner ℝ (scalarMap W (f - u)) (scalarMap W v.val)
    change energy W u v.val = μ * inner ℝ (scalarMap W u) (scalarMap W v.val) at h2
    simp only [energy, map_sub, inner_sub_left] at h1 h2 ⊢
    linarith
  have hpE := positivePart_energy_pairing W ho hb hc hn q
  have hpI := positivePart_scalar_pairing W ho hb hc hn q
  change energy W q v.val = energy W v.val v.val at hpE
  change inner ℝ (scalarMap W q) (scalarMap W v.val) = ‖scalarMap W v.val‖ ^ 2 at hpI
  have hbnd := ground_lower_bound W hd ho hb hc hn v
  have hle : (value W hd ho hb hc hn 0 - μ) * ‖scalarMap W v.val‖ ^ 2 ≤ 0 := by
    nlinarith
  have hzsq : ‖scalarMap W v.val‖ ^ 2 = 0 :=
    (mul_eq_zero.mp (le_antisymm hle (mul_nonneg (sub_pos.mpr hgap).le (sq_nonneg _)))).resolve_left
      (sub_pos.mpr hgap).ne'
  have hz : scalarMap W v.val = 0 := norm_eq_zero.mp (sq_eq_zero_iff.mp hzsq)
  have hzero : scalarMap W v.val =ᵐ[W.measure] (fun _ => 0) := by rw [hz]; exact Lp.coeFn_zero _ _ _
  have hqscalar : scalarMap W q = scalarMap W f - scalarMap W u := map_sub _ _ _
  filter_upwards [hzero, positivePart_scalar W ho hb hc hn q,
    Lp.coeFn_sub (scalarMap W f) (scalarMap W u)] with x hx hp hs
  change scalarMap W v.val x = max (scalarMap W q x) 0 at hp
  rw [hqscalar, hs, Pi.sub_apply] at hp
  have hnonpos := (le_max_left (scalarMap W f x - scalarMap W u x) 0).trans (hp.symm.trans hx).le
  exact sub_nonpos.mp hnonpos

theorem continuous_subcritical_comparison (f : graph W)
    (hf : ∀ v : space W, energy W f v.val = μ * inner ℝ (scalarMap W f) (scalarMap W v.val))
    {F : Space d → ℝ} (hF : ContinuousOn F (closure D))
    (hrep : scalarMap W f =ᵐ[W.measure] F) (hboundary : ∀ x ∈ frontier D, F x ≤ 1) :
    ∀ᵐ x ∂W.measure, scalarMap W f x ≤ scalarMap W (solution W hd ho hb hc hn μ hμ hgap) x := by
  apply subcritical_comparison W hd ho hb hc hn μ hμ hgap f hf
  have hcont : ContinuousOn (fun x => max (F x - 1) 0) (closure D) :=
    continuous_max.comp_continuousOn ((hF.sub continuousOn_const).prodMk continuousOn_const)
  apply continuous_zero_boundary_mem_of_bounded W ho hb hc hn hcont
  · have he : scalarMap W (f - constantOne W) = scalarMap W f - FiniteMean.oneL2 W.measure := by
      rw [map_sub, constantOne_scalar]
    filter_upwards [positivePart_scalar W ho hb hc hn (f - constantOne W), hrep,
      Lp.coeFn_sub (scalarMap W f) (FiniteMean.oneL2 W.measure), FiniteMean.oneL2_ae W.measure]
      with x hp hf' hs h1
    rw [hp, he, hs, Pi.sub_apply, hf', h1]
  · intro x hx
    exact max_eq_right (sub_nonpos.mpr (hboundary x hx))

end HotSpots.Dirichlet
