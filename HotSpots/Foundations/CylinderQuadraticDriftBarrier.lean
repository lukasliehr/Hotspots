import HotSpots.Foundations.CylinderEllipticBarrier
import HotSpots.Foundations.CylinderAxialDrift
import HotSpots.Foundations.NeumannQuadraticMoment

/-! A linear plus quadratic barrier localizes the actual mixed eigenfunction. -/
noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 400000
open MeasureTheory Set Filter
open scoped NNReal
namespace HotSpots.Cylinder
open WeightedSobolev
variable {n : ℕ} {A b ε : ℝ} {B : Set (Space n)} (hA : 0 < A) (ho : IsOpen B)
  (hb : Bornology.IsBounded B) (hc : Convex ℝ B) (hn : B.Nonempty)
  (W : Weight (domain A B))

def quadraticDriftBarrier (k κ : ℝ) (p : Space (n + 1)) : graph W :=
  k • (linearAxial hA ho hb hc hn W).val + κ • quadraticGraph W (domain_open ho) (domain_bounded hb) p

theorem quadraticDriftBarrier_scalar (k κ : ℝ) (p : Space (n + 1)) :
    scalarMap W (quadraticDriftBarrier hA ho hb hc hn W k κ p) =ᵐ[W.measure]
      fun z => k * axial n z + κ * ‖z - p‖ ^ 2 := by
  unfold quadraticDriftBarrier
  rw [map_add, map_smul, map_smul]
  filter_upwards [Lp.coeFn_add (k • scalarMap W (linearAxial hA ho hb hc hn W).val)
      (κ • scalarMap W (quadraticGraph W (domain_open ho) (domain_bounded hb) p)),
    Lp.coeFn_smul k (scalarMap W (linearAxial hA ho hb hc hn W).val),
    Lp.coeFn_smul κ (scalarMap W (quadraticGraph W (domain_open ho) (domain_bounded hb) p)),
    linearAxial_scalar hA ho hb hc hn W, quadraticGraph_scalar W (domain_open ho) (domain_bounded hb) p]
    with z ha hl hq hs ht
  simp only [ha, hl, hq, hs, ht, Pi.add_apply, Pi.smul_apply, smul_eq_mul]

theorem mixed_eigen_quadratic_barrier
    {a : Space n → ℝ} (hm : AEMeasurable a (volume.restrict B))
    (ha : ∀ y ∈ B, a y ∈ Icc 2 b) (hε : 0 ≤ ε)
    (hw : (fun z => (W.density z : ℝ)) =ᵐ[volume.restrict (domain A B)]
      ConditionalKernel.jointDensity ε a)
    {U : Space (n + 1) → ℝ} {L : ℝ≥0} (hL : LipschitzOnWith L U (domain A B))
    (hU : ∀ᵐ z ∂volume.restrict (domain A B), (W.density z : ℝ) = Real.exp (-U z))
    {R : ℝ} (hdiam : ∀ z ∈ domain A B, ∀ y ∈ domain A B, ‖z - y‖ ≤ R)
    {p : Space (n + 1)} (hp : p ∈ closure (domain A B))
    {k κ ev Λ : ℝ} (hk : 0 ≤ k) (hκ : 0 ≤ κ) (hev : 0 ≤ ev) (hΛ : ev ≤ Λ)
    (hsize : Λ + 1 + κ * (2 * (n + 1 : ℕ) + 2 * (L : ℝ) * R) ≤ k * b)
    (hcold : ∀ z ∈ domain A B, κ * ‖z - p‖ ^ 2 < 1 → a (coordinate n z).2 = b)
    (u : mixedSpace hA ho hb hc hn W)
    (hu : ∀ v : mixedSpace hA ho hb hc hn W,
      energy W u.val v.val = ev * inner ℝ (scalarMap W u.val) (scalarMap W v.val))
    (hub : ∀ᵐ z ∂W.measure, scalarMap W u.val z ≤ 1) :
    ∀ᵐ z ∂W.measure, scalarMap W u.val z ≤ k * axial n z + κ * ‖z - p‖ ^ 2 := by
  letI : IsFiniteMeasure (volume.restrict (domain A B)) :=
    ⟨by simpa using (domain_bounded hb).measure_lt_top (μ := volume)⟩
  let w := quadraticDriftBarrier hA ho hb hc hn W k κ p
  have hwr := quadraticDriftBarrier_scalar hA ho hb hc hn W k κ p
  have hdom : ∀ᵐ z ∂W.measure, z ∈ domain A B := W.ae_iff.mpr (ae_restrict_mem (domain_open ho).measurableSet)
  have hw0 : ∀ᵐ z ∂W.measure, 0 ≤ scalarMap W w z := by
    filter_upwards [hwr, hdom] with z hz hdz
    rw [hz]
    exact add_nonneg (mul_nonneg hk hdz.1.1.le) (mul_nonneg hκ (sq_nonneg _))
  have hle := elliptic_barrier_le hA ho hb hc hn W hev hΛ u w hu hub hw0 (by
    intro v hv hs
    have hInt := (Lp.memLp (scalarMap W v.val)).integrable (by norm_num)
    have hI0 : 0 ≤ ∫ z, scalarMap W v.val z ∂W.measure := integral_nonneg_of_ae hv
    have hax : b * (∫ z, scalarMap W v.val z ∂W.measure) ≤
        energy W (linearAxial hA ho hb hc hn W).val v.val := by
      apply le_trans _ (linearAxial_drift_lower hA ho hb hc hn W hm ha hw v.val
        ((mem_mixedSpace hA ho hb hc hn W v.val).mp v.property) hv)
      rw [← integral_const_mul]
      apply integral_mono_ae (hInt.const_mul b)
        ((axial_drift_memLp ho hb W hm ha).integrable_mul (Lp.memLp _))
      filter_upwards [hv, hs, hub, hwr, hdom] with z hvz hsz huz hwz hdz
      dsimp only [Pi.mul_apply]
      by_cases hv0 : scalarMap W v.val z = 0
      · simp only [hv0, mul_zero, le_refl]
      have hlt : scalarMap W w z < scalarMap W u.val z := lt_of_not_ge (fun h => hv0 (hsz h))
      have hq : κ * ‖z - p‖ ^ 2 < 1 := by
        have hkx : 0 ≤ k * axial n z := mul_nonneg hk hdz.1.1.le
        change scalarMap W (quadraticDriftBarrier hA ho hb hc hn W k κ p) z < _ at hlt
        rw [hwz] at hlt
        linarith
      rw [hcold z hdz hq]
      exact mul_le_mul_of_nonneg_right (le_add_of_nonneg_right
        (mul_nonneg (mul_nonneg (by norm_num) hε) hdz.1.1.le)) hvz
    have hq := quadraticGraph_weak_closure W (domain_open ho) (domain_bounded hb)
      (domain_convex hc) (domain_nonempty hA hn) hL hU hdiam hp v.val hv
    have hOne : inner ℝ (FiniteMean.oneL2 W.measure) (scalarMap W v.val) =
        ∫ z, scalarMap W v.val z ∂W.measure := by
      rw [L2.inner_def]
      apply integral_congr_ae
      filter_upwards [FiniteMean.oneL2_ae W.measure] with z hz
      simp only [RCLike.inner_apply, conj_trivial, hz, mul_one]
    rw [hOne] at hq
    have hx := mul_le_mul_of_nonneg_left hax hk
    have hqx := mul_nonneg hκ hq
    have hsz := mul_le_mul_of_nonneg_right hsize hI0
    change (Λ + 1) * (∫ z, scalarMap W v.val z ∂W.measure) ≤ energy W
      (k • (linearAxial hA ho hb hc hn W).val + κ • quadraticGraph W (domain_open ho) (domain_bounded hb) p) v.val
    have he : energy W
        (k • (linearAxial hA ho hb hc hn W).val + κ • quadraticGraph W (domain_open ho) (domain_bounded hb) p) v.val =
        k * energy W (linearAxial hA ho hb hc hn W).val v.val +
        κ * energy W (quadraticGraph W (domain_open ho) (domain_bounded hb) p) v.val := by
      simp only [energy, map_add, map_smul, inner_add_left, real_inner_smul_left]
    rw [he]
    nlinarith)
  filter_upwards [hle, hwr] with z hz he
  exact hz.trans_eq he

end HotSpots.Cylinder
