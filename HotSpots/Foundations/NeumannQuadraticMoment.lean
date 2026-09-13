import HotSpots.Foundations.QuadraticWeakSupersolution
import HotSpots.Foundations.ClosureOrderBounds
import HotSpots.Foundations.ActualNeumannGradient

/-! The exact quadratic moment bound for the actual Neumann heat on the
original bounded convex domain, including centers and values on its closure. -/
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 800000
open MeasureTheory Set Filter
open scoped Topology NNReal ContDiff

namespace HotSpots.WeightedSobolev
variable {d : ℕ} {D : Set (Space d)} (W : Weight D)
  (ho : IsOpen D) (hb : Bornology.IsBounded D)
  [IsFiniteMeasure (volume.restrict D)]

theorem quadraticGraph_energy_center (a : Space d) (v : graph W) :
    energy W (quadraticGraph W ho hb a) v = energy W (quadraticGraph W ho hb 0) v -
      2 * inner ℝ a (∫ x, gradientMap W v x ∂W.measure) := by
  have hG : Integrable (gradientMap W v) W.measure := (Lp.memLp _).integrable (by norm_num)
  have hI := L2.integrable_inner (𝕜 := ℝ) (gradientMap W (quadraticGraph W ho hb 0)) (gradientMap W v)
  have he : (fun x => inner ℝ (gradientMap W (quadraticGraph W ho hb a) x) (gradientMap W v x))
      =ᵐ[W.measure] (fun x =>
        inner ℝ (gradientMap W (quadraticGraph W ho hb 0) x) (gradientMap W v x) -
          2 * inner ℝ a (gradientMap W v x)) := by
    filter_upwards [quadraticGraph_gradient W ho hb a, quadraticGraph_gradient W ho hb 0] with x hx h0
    rw [hx, h0, sub_zero, real_inner_smul_left, real_inner_smul_left, inner_sub_left]
    ring
  rw [energy_integral, integral_congr_ae he,
    integral_sub hI ((hG.const_inner a).const_mul 2), integral_const_mul, integral_inner hG a]
  rw [energy_integral]

theorem quadraticGraph_energy_continuous (v : graph W) :
    Continuous (fun a : Space d => energy W (quadraticGraph W ho hb a) v) := by
  have he : (fun a : Space d => energy W (quadraticGraph W ho hb a) v) =
      (fun a => energy W (quadraticGraph W ho hb 0) v -
        2 * inner ℝ a (∫ x, gradientMap W v x ∂W.measure)) :=
    funext (fun a => quadraticGraph_energy_center W ho hb a v)
  rw [he]
  fun_prop

variable (hc : Convex ℝ D) (hn : D.Nonempty)
  {U : Space d → ℝ} {L : ℝ≥0} (hL : LipschitzOnWith L U D)
  (hw : ∀ᵐ x ∂volume.restrict D, (W.density x : ℝ) = Real.exp (-U x))
  {R : ℝ} (hdiam : ∀ x ∈ D, ∀ y ∈ D, ‖x - y‖ ≤ R)

include hc hn hL hw hdiam in
theorem quadraticGraph_weak_closure {a : Space d} (ha : a ∈ closure D)
    (v : graph W) (hv : ∀ᵐ x ∂W.measure, 0 ≤ scalarMap W v x) :
    0 ≤ energy W (quadraticGraph W ho hb a) v +
      (2 * (d : ℝ) + 2 * (L : ℝ) * R) *
        inner ℝ (FiniteMean.oneL2 W.measure) (scalarMap W v) := by
  have hclosed : IsClosed {a : Space d |
      0 ≤ energy W (quadraticGraph W ho hb a) v +
        (2 * (d : ℝ) + 2 * (L : ℝ) * R) *
          inner ℝ (FiniteMean.oneL2 W.measure) (scalarMap W v)} :=
    isClosed_le continuous_const ((quadraticGraph_energy_continuous W ho hb v).add continuous_const)
  apply closure_minimal (t := {a : Space d |
    0 ≤ energy W (quadraticGraph W ho hb a) v +
      (2 * (d : ℝ) + 2 * (L : ℝ) * R) *
        inner ℝ (FiniteMean.oneL2 W.measure) (scalarMap W v)}) ?_ hclosed ha
  intro b hbD
  exact quadraticGraph_weak_interior W ho hb hc hn hL hw hbD (fun x hx => hdiam x hx b hbD) v hv

include hL hw hdiam in
theorem neumann_quadratic_moment_ae (hd : 0 < d) {a : Space d} (ha : a ∈ closure D) (t : ℝ≥0) :
    ∀ᵐ x ∂W.measure,
      0 ≤ neumannHeat W hd ho hb hc hn t (scalarMap W (quadraticGraph W ho hb a)) x ∧
      neumannHeat W hd ho hb hc hn t (scalarMap W (quadraticGraph W ho hb a)) x ≤
        ‖x - a‖ ^ 2 + (2 * (d : ℝ) + 2 * (L : ℝ) * R) * (t : ℝ) := by
  have hu := neumannHeat_supersolution W ho hb hc hn hd (quadraticGraph W ho hb a)
    (2 * (d : ℝ) + 2 * (L : ℝ) * R)
    (quadraticGraph_weak_closure W ho hb hc hn hL hw hdiam ha) t
  have hq : ∀ᵐ x ∂W.measure, 0 ≤ scalarMap W (quadraticGraph W ho hb a) x := by
    filter_upwards [quadraticGraph_scalar W ho hb a] with x hx
    rw [hx]
    positivity
  have hl := neumannHeat_nonnegative W hd ho hb hc hn t _ hq
  filter_upwards [hu, hl, quadraticGraph_scalar W ho hb a] with x hx hy hq
  exact ⟨hy, by simpa only [hq, mul_comm] using hx⟩

include hL hw hdiam in
theorem neumann_quadratic_moment_continuous (hd : 0 < d)
    {a : Space d} (ha : a ∈ closure D) (t : ℝ≥0)
    {F : Space d → ℝ} (hF : ContinuousOn F (closure D))
    (hrep : neumannHeat W hd ho hb hc hn t (scalarMap W (quadraticGraph W ho hb a)) =ᵐ[W.measure] F) :
    ∀ x ∈ closure D,
      0 ≤ F x ∧ F x ≤ ‖x - a‖ ^ 2 + (2 * (d : ℝ) + 2 * (L : ℝ) * R) * (t : ℝ) := by
  have h := neumann_quadratic_moment_ae W ho hb hc hn hL hw hdiam hd ha t
  have hlow : ∀ᵐ x ∂volume.restrict D, 0 ≤ F x := by
    apply W.ae_iff.mp
    filter_upwards [h, hrep] with x hx he
    simpa only [he] using hx.1
  have hupper : ∀ᵐ x ∂volume.restrict D,
      F x ≤ ‖x - a‖ ^ 2 + (2 * (d : ℝ) + 2 * (L : ℝ) * R) * (t : ℝ) := by
    apply W.ae_iff.mp
    filter_upwards [h, hrep] with x hx he
    simpa only [he] using hx.2
  exact fun x hx => ⟨StatementAudit.closure_nonneg_of_ae ho hF hlow x hx,
    StatementAudit.closure_le_of_ae ho hF
      ((ClassicalPDE.radiusSquare_smooth a).continuous.continuousOn.add continuousOn_const) hupper x hx⟩

theorem quadraticGraph_memLp_top (a : Space d) :
    MemLp (scalarMap W (quadraticGraph W ho hb a)) (⊤ : ENNReal) W.measure := by
  obtain ⟨M, hM⟩ := hb.isCompact_closure.exists_bound_of_continuousOn
    (ClassicalPDE.radiusSquare_smooth a).continuous.continuousOn
  apply OrderL2.memLp_top_of_ae_norm_bound _ M
  filter_upwards [quadraticGraph_scalar W ho hb a,
    W.ae_iff.mpr (ae_restrict_mem ho.measurableSet)] with x hx hxD
  rw [hx]
  exact hM x (subset_closure hxD)

include hL hw hdiam in
theorem actual_neumann_quadratic_moment (hd : 0 < d) (hUc : ConvexOn ℝ D U)
    {a : Space d} (ha : a ∈ closure D) (t : ℝ≥0) :
    ∃ F : Space d → ℝ, ContinuousOn F (closure D) ∧
      neumannHeat W hd ho hb hc hn t (scalarMap W (quadraticGraph W ho hb a)) =ᵐ[W.measure] F ∧
      (∀ x ∈ closure D, 0 ≤ F x ∧
        F x ≤ ‖x - a‖ ^ 2 + (2 * (d : ℝ) + 2 * (L : ℝ) * R) * (t : ℝ)) := by
  rcases eq_or_lt_of_le (show (0 : ℝ≥0) ≤ t from bot_le) with ht | ht
  · subst t
    refine ⟨ClassicalPDE.radiusSquare a, (ClassicalPDE.radiusSquare_smooth a).continuous.continuousOn, ?_, ?_⟩
    · simpa only [neumannHeat_zero, ContinuousLinearMap.id_apply, ClassicalPDE.radiusSquare] using!
        quadraticGraph_scalar W ho hb a
    · intro x hx
      exact ⟨sq_nonneg _, by simp [ClassicalPDE.radiusSquare]⟩
  · obtain ⟨F, hF, hbound, he⟩ := (actual_neumann_heat_gradient W hd ho hb hc hn hL hUc hw t ht
      (scalarMap W (quadraticGraph W ho hb a)) (quadraticGraph_memLp_top W ho hb a)).1
    exact ⟨F, hF.continuousOn, he,
      neumann_quadratic_moment_continuous W ho hb hc hn hL hw hdiam hd ha t hF.continuousOn he⟩

end HotSpots.WeightedSobolev
