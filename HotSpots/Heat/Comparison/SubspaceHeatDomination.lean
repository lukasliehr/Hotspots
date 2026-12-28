import HotSpots.Heat.Comparison.GraphEvolutionComparison
import HotSpots.Heat.Semigroup.LpClosedOrder

/-! The positive-part resolvent argument and the order passage through Euler
limits, shared by the actual mixed and compact-test Dirichlet spaces. -/
noncomputable section
set_option autoImplicit false
open MeasureTheory Set Filter
open scoped Topology
namespace HotSpots.WeightedSobolev
variable {d : ℕ} {D : Set (Space d)} (W : Weight D)
  (ho : IsOpen D) (hb : Bornology.IsBounded D) (hc : Convex ℝ D) (hn : D.Nonempty)

theorem resolvent_comparison (S : Submodule ℝ (graph W)) (u : S) (v : graph W)
    (f : ScalarL2 W) {s : ℝ} (hs : 0 ≤ s)
    (hmem : positivePart W ho hb hc hn (u.val - v) ∈ S)
    (hu : ∀ p : S, inner ℝ (scalarMap W u.val) (scalarMap W p.val) +
      s * energy W u.val p.val = inner ℝ f (scalarMap W p.val))
    (hv : ∀ p : graph W, inner ℝ (scalarMap W v) (scalarMap W p) +
      s * energy W v p = inner ℝ f (scalarMap W p)) :
    ∀ᵐ x ∂W.measure, scalarMap W u.val x ≤ scalarMap W v x := by
  let p := positivePart W ho hb hc hn (u.val - v)
  have ha := hu ⟨p, hmem⟩
  have hb' := hv p
  have he : inner ℝ (scalarMap W (u.val - v)) (scalarMap W p) +
      s * energy W (u.val - v) p ≤ 0 := by
    change inner ℝ (scalarMap W u.val) (scalarMap W p) +
      s * energy W u.val p = inner ℝ f (scalarMap W p) at ha
    simp only [energy, map_sub, inner_sub_left] at ha hb' ⊢
    linarith
  have hle := nonpositive_of_resolvent_test W ho hb hc hn (u.val - v) hs he
  rw [map_sub] at hle
  filter_upwards [hle, Lp.coeFn_sub (scalarMap W u.val) (scalarMap W v)] with x hx heq
  rw [heq, Pi.sub_apply] at hx
  exact sub_nonpos.mp hx

end HotSpots.WeightedSobolev

namespace HotSpots.OrderL2
variable {α : Type*} [MeasurableSpace α] {μ : Measure α}

theorem iterates_le (M N : Lp ℝ 2 μ → Lp ℝ 2 μ)
    (hm : ∀ f g, (∀ᵐ x ∂μ, f x ≤ g x) → ∀ᵐ x ∂μ, M f x ≤ M g x)
    (hn : ∀ f, (∀ᵐ x ∂μ, 0 ≤ f x) → ∀ᵐ x ∂μ, 0 ≤ N f x)
    (hle : ∀ f, (∀ᵐ x ∂μ, 0 ≤ f x) → ∀ᵐ x ∂μ, M f x ≤ N f x)
    (f : Lp ℝ 2 μ) (hf : ∀ᵐ x ∂μ, 0 ≤ f x) (j : ℕ) :
    ∀ᵐ x ∂μ, M^[j] f x ≤ N^[j] f x := by
  induction j with
  | zero => exact Eventually.of_forall fun _ => le_rfl
  | succ j ih =>
    rw [Function.iterate_succ_apply', Function.iterate_succ_apply']
    have hp := ae_mem_iterate N (Ici 0) hn f hf j
    filter_upwards [hm _ _ ih, hle _ hp] with x h1 h2
    exact h1.trans h2

theorem le_of_tendsto {f g : ℕ → Lp ℝ 2 μ} {u v : Lp ℝ 2 μ}
    (hf : Tendsto f atTop (𝓝 u)) (hg : Tendsto g atTop (𝓝 v))
    (hfg : ∀ j, ∀ᵐ x ∂μ, f j x ≤ g j x) : ∀ᵐ x ∂μ, u x ≤ v x := by
  have hlim := hg.sub hf
  have hpos : ∀ᵐ x ∂μ, 0 ≤ (v - u) x := by
    apply nonneg_of_tendsto hlim
    intro j
    filter_upwards [hfg j, Lp.coeFn_sub (g j) (f j)] with x hx he
    rw [he, Pi.sub_apply]
    exact sub_nonneg.mpr hx
  filter_upwards [hpos, Lp.coeFn_sub v u] with x hx he
  rw [he, Pi.sub_apply] at hx
  exact sub_nonneg.mp hx

end HotSpots.OrderL2
