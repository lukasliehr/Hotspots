import HotSpots.Sobolev.Cylinder.ShiftedGraphTruncation
import HotSpots.Heat.Semigroup.TruncationTests
import HotSpots.Spectrum.Forms.ConstantMode

/-! Exact energy and scalar identities for testing an upper barrier with
the shifted positive part. The constant is only an L2 datum. -/

noncomputable section
set_option autoImplicit false
open MeasureTheory Set Filter

namespace HotSpots.OrderL2

theorem inner_nonpos {α : Type*} [MeasurableSpace α] {μ : Measure α} (f g : Lp ℝ 2 μ)
    (hf : ∀ᵐ x ∂μ, f x ≤ 0) (hg : ∀ᵐ x ∂μ, 0 ≤ g x) : inner ℝ f g ≤ 0 := by
  rw [L2.inner_def]
  apply integral_nonpos_of_ae
  filter_upwards [hf, hg] with x hx hy
  change inner ℝ (f x) (g x) ≤ (0 : ℝ)
  simpa only [RCLike.inner_apply, conj_trivial] using mul_nonpos_of_nonneg_of_nonpos hy hx

end HotSpots.OrderL2

namespace HotSpots.WeightedSobolev

variable {d : ℕ} {K : Set (Space d)}
variable (W : Weight K) (ho : IsOpen K) (hb : Bornology.IsBounded K) (hc : Convex ℝ K) (hn : K.Nonempty)

theorem shiftedPositivePart_nonneg (c : ℝ) (u : graph W) :
    ∀ᵐ x ∂W.measure, 0 ≤ scalarMap W (shiftedPositivePart W ho hb hc hn c u) x := by
  filter_upwards [shiftedPositivePart_scalar W ho hb hc hn c u] with x hx
  rw [hx]
  exact le_max_right _ _

theorem shiftedPositivePart_energy (c : ℝ) (u : graph W) :
    energy W u (shiftedPositivePart W ho hb hc hn c u) =
      energy W (shiftedPositivePart W ho hb hc hn c u) (shiftedPositivePart W ho hb hc hn c u) := by
  rw [energy_integral, energy_integral]
  apply integral_congr_ae
  filter_upwards [shiftedPositivePart_gradient W ho hb hc hn c u] with x hx
  rw [hx]
  split_ifs <;> simp

theorem shiftedPositivePart_inner [IsFiniteMeasure (volume.restrict K)] (c : ℝ) (u : graph W) :
    inner ℝ (scalarMap W u - c • FiniteMean.oneL2 W.measure)
      (scalarMap W (shiftedPositivePart W ho hb hc hn c u)) =
      ‖scalarMap W (shiftedPositivePart W ho hb hc hn c u)‖ ^ 2 := by
  rw [← real_inner_self_eq_norm_sq (x := scalarMap W (shiftedPositivePart W ho hb hc hn c u)),
    L2.inner_def, L2.inner_def]
  apply integral_congr_ae
  filter_upwards [shiftedPositivePart_scalar W ho hb hc hn c u,
    Lp.coeFn_sub (scalarMap W u) (c • FiniteMean.oneL2 W.measure),
    FiniteMean.smul_oneL2_ae W.measure c] with x hx hsub hconst
  rw [hx, hsub, Pi.sub_apply, hconst]
  simp only [RCLike.inner_apply, conj_trivial]
  by_cases hpos : c < scalarMap W u x
  · rw [max_eq_left (sub_nonneg.mpr hpos.le)]
  · rw [max_eq_right (sub_nonpos.mpr (le_of_not_gt hpos)), zero_mul, mul_zero]

theorem le_of_shiftedPositivePart_zero (c : ℝ) (u : graph W)
    (hu : scalarMap W (shiftedPositivePart W ho hb hc hn c u) = 0) :
    ∀ᵐ x ∂W.measure, scalarMap W u x ≤ c := by
  have hz : scalarMap W (shiftedPositivePart W ho hb hc hn c u) =ᵐ[W.measure] fun _ => 0 := by
    rw [hu]
    exact Lp.coeFn_zero _ _ _
  filter_upwards [shiftedPositivePart_scalar W ho hb hc hn c u, hz] with x hx hzero
  have hm : max (scalarMap W u x - c) 0 = 0 := hx.symm.trans hzero
  exact sub_nonpos.mp ((le_max_left _ _).trans_eq hm)

theorem nonneg_of_negativePart_test (u : graph W) (f : ScalarL2 W) (s : ℝ) (hs : 0 < s)
    (hf : ∀ᵐ x ∂W.measure, 0 ≤ f x)
    (he : inner ℝ (scalarMap W u) (scalarMap W (negativePart W ho hb hc hn u)) +
      s * energy W u (negativePart W ho hb hc hn u) = inner ℝ f (scalarMap W (negativePart W ho hb hc hn u))) :
    ∀ᵐ x ∂W.measure, 0 ≤ scalarMap W u x := by
  let v := negativePart W ho hb hc hn u
  have hi := negativePart_inner W ho hb hc hn u
  have hE := negativePart_energy W ho hb hc hn u
  have hrhs : 0 ≤ inner ℝ f (scalarMap W v) :=
    OrderL2.inner_nonneg f _ hf (negativePart_nonneg W ho hb hc hn u)
  have hzsq : ‖scalarMap W v‖ ^ 2 = 0 := by
    change inner ℝ (scalarMap W u) (scalarMap W v) = -‖scalarMap W v‖ ^ 2 at hi
    change energy W u v = -energy W v v at hE
    change inner ℝ (scalarMap W u) (scalarMap W v) + s * energy W u v = inner ℝ f (scalarMap W v) at he
    nlinarith [sq_nonneg ‖scalarMap W v‖, mul_nonneg hs.le (energy_nonneg W v)]
  exact nonneg_of_negativePart_zero W ho hb hc hn u (norm_eq_zero.mp (sq_eq_zero_iff.mp hzsq))

theorem le_of_shiftedPositivePart_test [IsFiniteMeasure (volume.restrict K)]
    (u : graph W) (f : ScalarL2 W) (s : ℝ) (hs : 0 < s) (c : ℝ)
    (hf : ∀ᵐ x ∂W.measure, f x ≤ c)
    (he : inner ℝ (scalarMap W u) (scalarMap W (shiftedPositivePart W ho hb hc hn c u)) +
      s * energy W u (shiftedPositivePart W ho hb hc hn c u) =
        inner ℝ f (scalarMap W (shiftedPositivePart W ho hb hc hn c u))) :
    ∀ᵐ x ∂W.measure, scalarMap W u x ≤ c := by
  let v := shiftedPositivePart W ho hb hc hn c u
  have hi : inner ℝ (scalarMap W u - c • FiniteMean.oneL2 W.measure) (scalarMap W v) = ‖scalarMap W v‖ ^ 2 :=
    shiftedPositivePart_inner W ho hb hc hn c u
  have hE : energy W u v = energy W v v := shiftedPositivePart_energy W ho hb hc hn c u
  have hdiff : ∀ᵐ x ∂W.measure, (f - c • FiniteMean.oneL2 W.measure) x ≤ 0 := by
    filter_upwards [hf, Lp.coeFn_sub f (c • FiniteMean.oneL2 W.measure),
      FiniteMean.smul_oneL2_ae W.measure c] with x hx hsub hconst
    rw [hsub, Pi.sub_apply, hconst]
    exact sub_nonpos.mpr hx
  have hrhs : inner ℝ (f - c • FiniteMean.oneL2 W.measure) (scalarMap W v) ≤ 0 :=
    OrderL2.inner_nonpos _ _ hdiff (shiftedPositivePart_nonneg W ho hb hc hn c u)
  rw [inner_sub_left] at hi hrhs
  change inner ℝ (scalarMap W u) (scalarMap W v) + s * energy W u v = inner ℝ f (scalarMap W v) at he
  have hzsq : ‖scalarMap W v‖ ^ 2 = 0 := by
    nlinarith [sq_nonneg ‖scalarMap W v‖, mul_nonneg hs.le (energy_nonneg W v)]
  exact le_of_shiftedPositivePart_zero W ho hb hc hn c u (norm_eq_zero.mp (sq_eq_zero_iff.mp hzsq))

end HotSpots.WeightedSobolev
