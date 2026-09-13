import HotSpots.Foundations.SpectralPolynomialDecay
import HotSpots.Foundations.HilbertCoefficientTail
import Mathlib.Analysis.Calculus.UniformLimitsDeriv

/-! All positive-time L2 derivatives of spectral heat, from finite sums
and their coefficient tails. No eigenvalue counting estimate is needed. -/
noncomputable section
set_option autoImplicit false
open Filter Set
open scoped Topology NNReal ContDiff

namespace HotSpots.Spectral
variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]
  (b : HilbertBasis ℕ ℝ H) (μ : ℕ → ℝ) (hμ : ∀ i, 0 ≤ μ i)

def finiteL2HeatJet (S : Finset ℕ) (k : ℕ) (t : ℝ) (f : H) : H :=
  ∑ i ∈ S, (heatJetFactor k (μ i) t * inner ℝ f (b i)) • b i

theorem finiteL2HeatJet_deriv (S : Finset ℕ) (k : ℕ) (t : ℝ) (f : H) :
    HasDerivAt (fun s => finiteL2HeatJet b μ S k s f)
      (finiteL2HeatJet b μ S (k + 1) t f) t := by
  unfold finiteL2HeatJet
  simpa only [Finset.sum_apply] using! HasDerivAt.fun_sum (u := S)
    (fun i _ => ((heatJetFactor_deriv k (μ i) t).mul_const (inner ℝ f (b i))).smul_const (b i))

include hμ in
theorem finiteL2HeatJet_norm_le (S : Finset ℕ) (k : ℕ) {a t : ℝ}
    (ha : 0 < a) (hat : a ≤ t) (f : H) :
    ‖finiteL2HeatJet b μ S k t f‖ ≤ polynomialBound k a * ‖f‖ :=
  finite_multiplier_norm_le_input b S f _ (polynomialBound_nonneg k ha)
    (fun i _ => heatJetFactor_bound k ha hat (hμ i))

include hμ in
theorem finiteL2HeatJet_tail_le (N M k : ℕ) {a t : ℝ}
    (ha : 0 < a) (hat : a ≤ t) (f : H) :
    ‖finiteL2HeatJet b μ (Finset.Ico N M) k t f‖ ≤
      polynomialBound k a * ‖coefficientTail b N f‖ :=
  finite_tail_norm_le b N M f _ (polynomialBound_nonneg k ha)
    (fun i _ => heatJetFactor_bound k ha hat (hμ i))

theorem finiteL2HeatJet_sub (N M k : ℕ) (hNM : N ≤ M) (t : ℝ) (f : H) :
    finiteL2HeatJet b μ (Finset.range M) k t f - finiteL2HeatJet b μ (Finset.range N) k t f =
      finiteL2HeatJet b μ (Finset.Ico N M) k t f := by
  unfold finiteL2HeatJet
  exact (Finset.sum_Ico_eq_sub _ hNM).symm

include hμ in
theorem finiteL2HeatJet_uniformCauchy (k : ℕ) {a : ℝ} (ha : 0 < a) (f : H) :
    UniformCauchySeqOn (fun N t => finiteL2HeatJet b μ (Finset.range N) k t f) atTop (Ici a) := by
  apply Metric.uniformCauchySeqOn_iff.mpr
  intro ε hε
  have ht : Tendsto (fun N => polynomialBound k a * ‖coefficientTail b N f‖) atTop (𝓝 0) := by
    simpa only [mul_zero] using (coefficientTail_norm_tendsto b f).const_mul (polynomialBound k a)
  obtain ⟨N, hN⟩ := eventually_atTop.mp (ht.eventually (gt_mem_nhds hε))
  refine ⟨N, fun m hm n hn t hat => ?_⟩
  rcases le_total m n with hmn | hnm
  · rw [dist_comm, dist_eq_norm, finiteL2HeatJet_sub b μ m n k hmn]
    exact (finiteL2HeatJet_tail_le b μ hμ m n k ha hat f).trans_lt (hN m hm)
  · rw [dist_eq_norm, finiteL2HeatJet_sub b μ n m k hnm]
    exact (finiteL2HeatJet_tail_le b μ hμ n m k ha hat f).trans_lt (hN n hn)

def l2HeatJet (k : ℕ) (t : ℝ) (f : H) : H :=
  limUnder atTop (fun N => finiteL2HeatJet b μ (Finset.range N) k t f)

include hμ in
theorem finiteL2HeatJet_tendsto (k : ℕ) {t : ℝ} (ht : 0 < t) (f : H) :
    Tendsto (fun N => finiteL2HeatJet b μ (Finset.range N) k t f) atTop
      (𝓝 (l2HeatJet b μ k t f)) :=
  ((finiteL2HeatJet_uniformCauchy b μ hμ k ht f).cauchySeq
    (show t ∈ Ici t from by simp)).tendsto_limUnder

include hμ in
theorem finiteL2HeatJet_uniform (k : ℕ) {a : ℝ} (ha : 0 < a) (f : H) :
    TendstoUniformlyOn (fun N t => finiteL2HeatJet b μ (Finset.range N) k t f)
      (fun t => l2HeatJet b μ k t f) atTop (Ici a) :=
  (finiteL2HeatJet_uniformCauchy b μ hμ k ha f).tendstoUniformlyOn_of_tendsto
    (fun t ht => finiteL2HeatJet_tendsto b μ hμ k (ha.trans_le ht) f)

include hμ in
theorem l2HeatJet_norm_le (k : ℕ) {a t : ℝ} (ha : 0 < a) (hat : a ≤ t) (f : H) :
    ‖l2HeatJet b μ k t f‖ ≤ polynomialBound k a * ‖f‖ :=
  le_of_tendsto (finiteL2HeatJet_tendsto b μ hμ k (ha.trans_le hat) f).norm
    (Eventually.of_forall fun N => finiteL2HeatJet_norm_le b μ hμ (Finset.range N) k ha hat f)

include hμ in
theorem l2HeatJet_deriv (k : ℕ) {t : ℝ} (ht : 0 < t) (f : H) :
    HasDerivAt (fun s => l2HeatJet b μ k s f) (l2HeatJet b μ (k + 1) t f) t := by
  have hhalf : 0 < t / 2 := half_pos ht
  apply hasDerivAt_of_tendstoUniformlyOn isOpen_Ioi
    ((finiteL2HeatJet_uniform b μ hμ (k + 1) hhalf f).mono Ioi_subset_Ici_self)
    (Eventually.of_forall fun N x _ => finiteL2HeatJet_deriv b μ (Finset.range N) k x f)
    (fun x hx => finiteL2HeatJet_tendsto b μ hμ k (hhalf.trans hx) f)
  exact half_lt_self ht

theorem l2HeatJet_diagonal (k : ℕ) {t : ℝ} (ht : 0 < t) (f : H) :
    l2HeatJet b μ k t f =
      diagonal (fun i => heatJetFactor k (μ i) t) (polynomialBound k t)
        (polynomialBound_nonneg k ht)
        (fun i => by simpa only [Real.norm_eq_abs] using heatJetFactor_bound k ht le_rfl (hμ i)) b f := by
  apply tendsto_nhds_unique (finiteL2HeatJet_tendsto b μ hμ k ht f)
  exact (diagonal_hasSum _ _ _ _ b f).tendsto_sum_nat

include hμ in
theorem l2HeatJet_inner (k : ℕ) {t : ℝ} (ht : 0 < t) (f : H) (i : ℕ) :
    inner ℝ (l2HeatJet b μ k t f) (b i) = heatJetFactor k (μ i) t * inner ℝ f (b i) := by
  rw [l2HeatJet_diagonal b μ hμ k ht f, diagonal_inner]

theorem l2HeatJet_zero {t : ℝ} (ht : 0 < t) (f : H) :
    l2HeatJet b μ 0 t f = heat b μ hμ (⟨t, ht.le⟩ : ℝ≥0) f := by
  apply basis_ext b
  intro i
  calc
    _ = heatJetFactor 0 (μ i) t * inner ℝ f (b i) := l2HeatJet_inner b μ hμ 0 ht f i
    _ = heatFactor (μ i) (⟨t, ht.le⟩ : ℝ≥0) * inner ℝ f (b i) := by
      simp only [heatJetFactor, pow_zero, one_mul, heatFactor]
      change Real.exp (-t * μ i) * inner ℝ f (b i) =
        Real.exp (-μ i * t) * inner ℝ f (b i)
      congr 2
      ring
    _ = _ := (heat_inner b μ hμ (⟨t, ht.le⟩ : ℝ≥0) f i).symm

theorem l2HeatJet_semigroup (k : ℕ) (a : ℝ≥0) {t : ℝ} (ht : 0 < t) (f : H) :
    heat b μ hμ a (l2HeatJet b μ k t f) = l2HeatJet b μ k ((a : ℝ) + t) f := by
  apply basis_ext b
  intro i
  rw [heat_inner, l2HeatJet_inner b μ hμ k ht,
    l2HeatJet_inner b μ hμ k (add_pos_of_nonneg_of_pos a.coe_nonneg ht)]
  simp only [heatFactor, heatJetFactor]
  rw [show -(↑a + t) * μ i = -μ i * ↑a + -t * μ i by ring, Real.exp_add]
  ring

end HotSpots.Spectral
