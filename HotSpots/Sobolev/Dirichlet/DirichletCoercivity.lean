import HotSpots.Sobolev.Dirichlet.CompactTestCoercivity
import HotSpots.Barrel.HeatLift.OrdinaryNeumannHeatLift

/-! The exact coercive inequality on the full compact-test Dirichlet
closure, transferred from the compact smooth tests by graph convergence. -/

noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 1200000
open MeasureTheory Set Filter
open scoped Topology

namespace HotSpots.Dirichlet
open WeightedSobolev
variable {d : ℕ} {D : Set (Space d)} {R : ℝ}

theorem test_scalar_norm_sq (ho : IsOpen D) (φ : Sobolev.Test D) :
    ‖scalarMap (OrdinaryNeumann.weight D) (testPair (OrdinaryNeumann.weight D) φ)‖ ^ 2 =
      ∫ x in D, φ x ^ 2 := by
  rw [BoundedWeight.l2_norm_sq_integral]
  calc
    _ = ∫ x, φ x ^ 2 ∂(OrdinaryNeumann.weight D).measure := by
      apply integral_congr_ae
      filter_upwards [testPair_scalar (OrdinaryNeumann.weight D) ho φ] with x hx
      rw [hx, Real.norm_eq_abs, sq_abs]
    _ = _ := by rw [OrdinaryNeumann.weight, BoundedWeight.one_measure]

theorem test_energy (ho : IsOpen D) (φ : Sobolev.Test D) :
    energy (OrdinaryNeumann.weight D) (testPair (OrdinaryNeumann.weight D) φ)
      (testPair (OrdinaryNeumann.weight D) φ) = ∫ x in D, ‖gradient φ x‖ ^ 2 := by
  rw [testPair_eq_ofHasH1Gradient (OrdinaryNeumann.weight D) ho, energy_integral]
  calc
    _ = ∫ x, ‖gradient φ x‖ ^ 2 ∂(OrdinaryNeumann.weight D).measure := by
      apply integral_congr_ae
      filter_upwards [gradient_ofHasH1Gradient (OrdinaryNeumann.weight D)
        (hasH1Gradient_test φ.smooth φ.compact)] with x hx
      rw [hx, real_inner_self_eq_norm_sq]
    _ = _ := by rw [OrdinaryNeumann.weight, BoundedWeight.one_measure]

theorem coercivity_slab (ho : IsOpen D) (hb : Bornology.IsBounded D)
    (hR : 0 < R) (e : Space d) (he : ‖e‖ = 1)
    (hslab : ∀ x ∈ D, |inner ℝ e x| ≤ R)
    {u : graph (OrdinaryNeumann.weight D)} (hu : u ∈ space (OrdinaryNeumann.weight D)) :
    ‖scalarMap (OrdinaryNeumann.weight D) u‖ ^ 2 ≤
      4 * R ^ 2 * energy (OrdinaryNeumann.weight D) u u := by
  let W := OrdinaryNeumann.weight D
  let Q : Set (graph W) := {v | ‖scalarMap W v‖ ^ 2 ≤ 4 * R ^ 2 * energy W v v}
  have hQ : IsClosed Q := isClosed_le ((scalarMap W).continuous.norm.pow 2)
    (continuous_const.mul ((gradientMap W).continuous.inner (gradientMap W).continuous))
  have htest (φ : Sobolev.Test D) : testPair W φ ∈ Q := by
    change ‖scalarMap (OrdinaryNeumann.weight D) (testPair (OrdinaryNeumann.weight D) φ)‖ ^ 2 ≤ _
    rw [test_scalar_norm_sq ho, test_energy ho]
    exact compact_test_coercivity ho hR e he hslab φ
  have hcompact : (compactPairs W : Set (graph W)) ⊆ Q := by
    intro v hv
    obtain ⟨F, hF, hFD, hz⟩ := hv
    have hh := hasH1Gradient W v
    obtain ⟨_hext, f, hf, hs, _hf0, _hG0, ht, _hp⟩ :=
      Mollification.compact_interior_weighted_approximation ho hb hF hFD hh (W.ae_iff.mp hz)
    have heq : ofHasH1Gradient W hh = v := by
      apply scalarMap_injective W ho
      exact Lp.ext (scalar_ofHasH1Gradient W hh)
    rw [← heq]
    apply hQ.mem_of_tendsto (ht W)
    apply Eventually.of_forall
    intro j
    have hj := htest (⟨f j, (hs j).1, (hs j).2.1, (hs j).2.2⟩ : Sobolev.Test D)
    rw [testPair_eq_ofHasH1Gradient W ho] at hj
    exact hj
  have hucl : u ∈ closure (compactPairs W : Set (graph W)) := by
    rw [space_eq_compactPairs_closure _ ho hb] at hu
    exact hu
  exact closure_minimal hcompact hQ hucl

theorem coercivity_box (hd : 0 < d) (ho : IsOpen D) (hb : Bornology.IsBounded D)
    (hR : 0 < R) (hbox : ∀ x ∈ D, ∀ i : Fin d, |x i| ≤ R)
    {u : graph (OrdinaryNeumann.weight D)} (hu : u ∈ space (OrdinaryNeumann.weight D)) :
    ‖scalarMap (OrdinaryNeumann.weight D) u‖ ^ 2 ≤
      4 * R ^ 2 * energy (OrdinaryNeumann.weight D) u u := by
  let i : Fin d := ⟨0, hd⟩
  apply coercivity_slab ho hb hR (EuclideanSpace.single i 1) (by simp) _ hu
  intro x hx
  simpa only [EuclideanSpace.inner_single_left, map_one, one_mul] using hbox x hx i

theorem eq_zero_of_zero_energy (hd : 0 < d) (ho : IsOpen D) (hb : Bornology.IsBounded D)
    (hR : 0 < R) (hbox : ∀ x ∈ D, ∀ i : Fin d, |x i| ≤ R)
    {u : graph (OrdinaryNeumann.weight D)} (hu : u ∈ space (OrdinaryNeumann.weight D))
    (hE : energy (OrdinaryNeumann.weight D) u u = 0) : u = 0 := by
  have h := coercivity_box hd ho hb hR hbox hu
  rw [hE, mul_zero] at h
  have hn : ‖scalarMap (OrdinaryNeumann.weight D) u‖ = 0 := by
    nlinarith [norm_nonneg (scalarMap (OrdinaryNeumann.weight D) u)]
  apply scalarMap_injective (OrdinaryNeumann.weight D) ho
  rw [map_zero]
  exact norm_eq_zero.mp hn

end HotSpots.Dirichlet
