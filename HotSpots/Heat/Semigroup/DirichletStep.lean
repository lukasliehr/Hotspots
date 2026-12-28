import HotSpots.Spectrum.Dirichlet.DirichletSpectrum
import HotSpots.Sobolev.Dirichlet.DirichletOrderIdeal
import HotSpots.Heat.Semigroup.SubspaceStep
import HotSpots.Heat.Semigroup.ShiftedTruncationTests

/-! Actual positive-step resolvents in the compact-test Dirichlet space. -/
noncomputable section
set_option autoImplicit false
open MeasureTheory Set Filter
namespace HotSpots.Dirichlet
open WeightedSobolev
variable {d : ℕ} {D : Set (Space d)} (W : Weight D)

theorem inclusion_norm_le_one : ‖inclusion W‖ ≤ 1 := subspaceScalarMap_norm_le_one W (space W)

def stepLift (s : ℝ) (hs : 0 < s) : ScalarL2 W →L[ℝ] space W :=
  Variational.stepLift (V := space W) (H := ScalarL2 W) (inclusion W) (inclusion_norm_le_one W) s hs

def step (s : ℝ) (hs : 0 < s) : ScalarL2 W →L[ℝ] ScalarL2 W :=
  Variational.stepResolvent (V := space W) (H := ScalarL2 W) (inclusion W) (inclusion_norm_le_one W) s hs

theorem step_variational (s : ℝ) (hs : 0 < s) (f : ScalarL2 W) (v : space W) :
    inner ℝ (scalarMap W (stepLift W s hs f).val) (scalarMap W v.val) +
      s * energy W (stepLift W s hs f).val v.val = inner ℝ f (scalarMap W v.val) :=
  subspace_step_variational W (space W) (inclusion_norm_le_one W) s hs f v

theorem step_norm_le (s : ℝ) (hs : 0 < s) (f : ScalarL2 W) : ‖step W s hs f‖ ≤ ‖f‖ :=
  Variational.stepResolvent_norm_le (V := space W) (H := ScalarL2 W) _ _ _ _ _

variable (ho : IsOpen D) (hb : Bornology.IsBounded D) (hc : Convex ℝ D) (hn : D.Nonempty)
include ho hb hc hn

theorem shiftedPositivePart_mem_space {u : graph W} (hu : u ∈ space W) (c : ℝ) (hc0 : 0 ≤ c) :
    shiftedPositivePart W ho hb hc hn c u ∈ space W := by
  apply order_ideal W ho hb hc hn (positivePart_mem_space W ho hb hc hn hu)
  filter_upwards [shiftedPositivePart_scalar W ho hb hc hn c u,
    positivePart_scalar W ho hb hc hn u] with x hs hp
  rw [hs, hp]
  exact ⟨le_max_right _ _, max_le_max (sub_le_self _ hc0) le_rfl⟩

theorem step_nonnegative (s : ℝ) (hs : 0 < s) (f : ScalarL2 W)
    (hf : ∀ᵐ x ∂W.measure, 0 ≤ f x) : ∀ᵐ x ∂W.measure, 0 ≤ step W s hs f x := by
  let u := stepLift W s hs f
  exact nonneg_of_negativePart_test W ho hb hc hn u.val f s hs hf
    (step_variational W s hs f
      ⟨negativePart W ho hb hc hn u.val, negativePart_mem_space W ho hb hc hn u.2⟩)

theorem step_order (s : ℝ) (hs : 0 < s) (f g : ScalarL2 W)
    (hfg : ∀ᵐ x ∂W.measure, f x ≤ g x) :
    ∀ᵐ x ∂W.measure, step W s hs f x ≤ step W s hs g x := by
  have hdiff : ∀ᵐ x ∂W.measure, 0 ≤ (g - f) x := by
    filter_upwards [hfg, Lp.coeFn_sub g f] with x hx hsub
    rw [hsub, Pi.sub_apply]
    exact sub_nonneg.mpr hx
  have hout := step_nonnegative W ho hb hc hn s hs (g - f) hdiff
  rw [map_sub] at hout
  filter_upwards [hout, Lp.coeFn_sub (step W s hs g) (step W s hs f)] with x hx hsub
  rw [hsub, Pi.sub_apply] at hx
  exact sub_nonneg.mp hx

theorem step_upper_bound (s : ℝ) (hs : 0 < s) (f : ScalarL2 W) (c : ℝ) (hc0 : 0 ≤ c)
    (hf : ∀ᵐ x ∂W.measure, f x ≤ c) : ∀ᵐ x ∂W.measure, step W s hs f x ≤ c := by
  let : IsFiniteMeasure (volume.restrict D) := ⟨by simpa using hb.measure_lt_top (μ := volume)⟩
  let u := stepLift W s hs f
  exact le_of_shiftedPositivePart_test W ho hb hc hn u.val f s hs c hf
    (step_variational W s hs f ⟨shiftedPositivePart W ho hb hc hn c u.val,
      shiftedPositivePart_mem_space W ho hb hc hn u.2 c hc0⟩)

end HotSpots.Dirichlet
