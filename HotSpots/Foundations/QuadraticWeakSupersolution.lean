import HotSpots.Foundations.WeightedHomothetyBound
import HotSpots.Foundations.ScalarExtremum
import HotSpots.Foundations.QuadraticParabolicBarrier
import HotSpots.Foundations.ConvexNonnegativeDensity
import HotSpots.Foundations.NeumannHeatSupersolution

/-! The inward homothety proves the exact quadratic weak supersolution
on the original convex domain with a Lipschitz potential. -/
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 800000
open MeasureTheory Set Filter
open scoped Topology NNReal ContDiff

namespace HotSpots.ConvexDomain
open WeightedSobolev
variable {d : ℕ} {D : Set (Space d)} (W : Weight D)
  (ho : IsOpen D) (hb : Bornology.IsBounded D) (hc : Convex ℝ D)

include ho hb hc in
theorem potential_radial_test_inequality
    {U : Space d → ℝ} {L : ℝ≥0} (hL : LipschitzOnWith L U D)
    (hw : ∀ᵐ x ∂volume.restrict D, (W.density x : ℝ) = Real.exp (-U x))
    {a : Space d} (ha : a ∈ D) {R : ℝ} (hR : ∀ x ∈ D, ‖x - a‖ ≤ R)
    {f : Space d → ℝ} (hf : ContDiff ℝ 1 f) (hp : ∀ x, 0 ≤ f x) :
    0 ≤ (∫ x, inner ℝ (gradient f x) (x - a) ∂W.measure) +
      ((d : ℝ) + (L : ℝ) * R) * ∫ x, f x ∂W.measure := by
  let : IsFiniteMeasure (volume.restrict D) := ⟨by simpa using hb.measure_lt_top (μ := volume)⟩
  let I : ℝ := ∫ x, f x ∂W.measure
  let A : ℝ → ℝ := fun t => Real.exp ((L : ℝ) * R * (1 - t)) * (t ^ d)⁻¹
  let F : ℝ → ℝ := fun t => ∫ x, f (homothety a t x) ∂W.measure
  have hμ : ∀ᵐ x ∂W.measure, x ∈ closure D :=
    W.ae_iff.mpr ((ae_restrict_mem ho.measurableSet).mono fun x hx => subset_closure hx)
  have hdF := homothety_integral_hasDerivAt hb.isCompact_closure hμ hf a
  have hdExp : HasDerivAt (fun t : ℝ => Real.exp ((L : ℝ) * R * (1 - t)))
      (-((L : ℝ) * R)) 1 := by
    simpa using ((((hasDerivAt_const (1 : ℝ) (1 : ℝ)).sub (hasDerivAt_id (1 : ℝ))).const_mul
      ((L : ℝ) * R)).exp)
  have hdInv : HasDerivAt (fun t : ℝ => (t ^ d)⁻¹) (-(d : ℝ)) 1 := by
    simpa using! ((hasDerivAt_id (1 : ℝ)).pow d).inv (by simp)
  have hdA : HasDerivAt A (-((L : ℝ) * R) - (d : ℝ)) 1 := by
    simpa [A, sub_eq_add_neg] using! hdExp.mul hdInv
  have hd : HasDerivAt (fun t => F t - A t * I)
      ((∫ x, inner ℝ (gradient f x) (x - a) ∂W.measure) -
        (-((L : ℝ) * R) - (d : ℝ)) * I) 1 := hdF.sub (hdA.mul_const I)
  have hmax : ∀ᶠ t in 𝓝[<] (1 : ℝ), F t - A t * I ≤ F 1 - A 1 * I := by
    have hpos : ∀ᶠ t in 𝓝[<] (1 : ℝ), 0 < t :=
      eventually_nhdsWithin_of_eventually_nhds (lt_mem_nhds zero_lt_one)
    filter_upwards [hpos, self_mem_nhdsWithin] with t ht ht1
    have hh := potential_homothety_integral_le W ho hb hc hL hw ha hR ht ht1.le hf.continuous hp
    have hF1 : F 1 = I := by simp [F, I, homothety]
    have hA1 : A 1 = 1 := by simp [A]
    rw [hF1, hA1, one_mul, sub_self]
    exact sub_nonpos.mpr hh
  have h := ScalarExtremum.left_max_derivative_nonneg hd.hasDerivWithinAt hmax
  dsimp only [I] at h
  nlinarith

end HotSpots.ConvexDomain

namespace HotSpots.WeightedSobolev
variable {d : ℕ} {D : Set (Space d)} (W : Weight D)
  (ho : IsOpen D) (hb : Bornology.IsBounded D)

def quadraticGraph (a : Space d) : graph W :=
  ofHasH1Gradient W (bounded_contDiff_hasH1Gradient ho hb
    ((ClassicalPDE.radiusSquare_smooth a).of_le (by simp)))

theorem quadraticGraph_scalar (a : Space d) :
    scalarMap W (quadraticGraph W ho hb a) =ᵐ[W.measure] fun x => ‖x - a‖ ^ 2 :=
  scalar_ofHasH1Gradient W _

theorem quadraticGraph_gradient (a : Space d) :
    gradientMap W (quadraticGraph W ho hb a) =ᵐ[W.measure] fun x => (2 : ℝ) • (x - a) := by
  exact (gradient_ofHasH1Gradient W _).trans
    (Eventually.of_forall (ClassicalPDE.radiusSquare_gradient a))

variable [IsFiniteMeasure (volume.restrict D)] (hc : Convex ℝ D) (hn : D.Nonempty)

include hc hn in
theorem quadraticGraph_weak_interior
    {U : Space d → ℝ} {L : ℝ≥0} (hL : LipschitzOnWith L U D)
    (hw : ∀ᵐ x ∂volume.restrict D, (W.density x : ℝ) = Real.exp (-U x))
    {a : Space d} (ha : a ∈ D) {R : ℝ} (hR : ∀ x ∈ D, ‖x - a‖ ≤ R)
    (v : graph W) (hv : ∀ᵐ x ∂W.measure, 0 ≤ scalarMap W v x) :
    0 ≤ energy W (quadraticGraph W ho hb a) v +
      (2 * (d : ℝ) + 2 * (L : ℝ) * R) *
        inner ℝ (FiniteMean.oneL2 W.measure) (scalarMap W v) := by
  obtain ⟨f, hf, hs, hlim⟩ := exists_nonnegative_smooth_graph_approximation W ho hb hc hn
    (hasH1Gradient W v) (W.ae_iff.mp hv)
  have hvEq : ofHasH1Gradient W (hasH1Gradient W v) = v := by
    apply scalarMap_injective W ho
    exact Lp.ext (scalar_ofHasH1Gradient W _)
  rw [hvEq] at hlim
  let F : graph W → ℝ := fun z => energy W (quadraticGraph W ho hb a) z +
    (2 * (d : ℝ) + 2 * (L : ℝ) * R) *
      inner ℝ (FiniteMean.oneL2 W.measure) (scalarMap W z)
  have hF : Continuous F := by
    apply Continuous.add
    · change Continuous (fun z : graph W => inner ℝ
        (gradientMap W (quadraticGraph W ho hb a)) (gradientMap W z))
      exact continuous_const.inner (gradientMap W).continuous
    · exact continuous_const.mul (continuous_const.inner (scalarMap W).continuous)
  apply ge_of_tendsto ((hF.tendsto v).comp hlim)
  apply Eventually.of_forall
  intro n
  have htest := ConvexDomain.potential_radial_test_inequality W ho hb hc hL hw ha hR
    ((hs n).1.of_le (by simp)) (hs n).2.2
  have hE : energy W (quadraticGraph W ho hb a) (ofHasH1Gradient W (hf n)) =
      2 * ∫ x, inner ℝ (gradient (f n) x) (x - a) ∂W.measure := by
    rw [energy_integral, ← integral_const_mul]
    apply integral_congr_ae
    filter_upwards [quadraticGraph_gradient W ho hb a, gradient_ofHasH1Gradient W (hf n)] with x hx hy
    rw [hx, hy, real_inner_smul_left, real_inner_comm]
  have hI : inner ℝ (FiniteMean.oneL2 W.measure) (scalarMap W (ofHasH1Gradient W (hf n))) =
      ∫ x, f n x ∂W.measure := by
    rw [L2.inner_def]
    apply integral_congr_ae
    filter_upwards [FiniteMean.oneL2_ae W.measure, scalar_ofHasH1Gradient W (hf n)] with x hx hy
    simp only [hx, hy, RCLike.inner_apply, conj_trivial, mul_one]
  change 0 ≤ energy W (quadraticGraph W ho hb a) (ofHasH1Gradient W (hf n)) + _ * _
  rw [hE, hI]
  nlinarith [htest]

end HotSpots.WeightedSobolev
