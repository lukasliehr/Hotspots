import HotSpots.Heat.Continuity.NeumannContinuousHeat
import HotSpots.Heat.Continuity.UniformScaledContraction

/-! Uniform transfer of convergent continuous initial data through ordinary
fixed-domain Neumann heat, including a convergent scalar prefactor. -/

noncomputable section
set_option autoImplicit false
open MeasureTheory Set Filter
open scoped Topology NNReal

namespace HotSpots

/-- If real exponents converge, their exponential time factors converge
uniformly on every compact nonnegative time interval and have one eventual
uniform bound there. -/
theorem exp_mul_time_tendstoUniformlyOn
    {I : Type*} {l : Filter I} {lambda : I → ℝ} {lambda0 : ℝ}
    (hlambda : Tendsto lambda l (𝓝 lambda0)) (T : ℝ≥0) :
    TendstoUniformlyOn
        (fun i (t : ℝ≥0) => Real.exp (lambda i * (t : ℝ)))
        (fun t : ℝ≥0 => Real.exp (lambda0 * (t : ℝ))) l (Icc 0 T) ∧
      ∃ A : ℝ, 0 ≤ A ∧ ∀ᶠ i in l, ∀ t ∈ Icc (0 : ℝ≥0) T,
        |Real.exp (lambda i * (t : ℝ))| ≤ A := by
  have hnear : ∀ᶠ i in l, lambda i ∈ Ioo (lambda0 - 1) (lambda0 + 1) :=
    hlambda.eventually (Ioo_mem_nhds (by linarith) (by linarith))
  constructor
  · apply Metric.tendstoUniformlyOn_iff.mpr
    intro ε hε
    let K : Set (ℝ × ℝ≥0) :=
      Icc (lambda0 - 1) (lambda0 + 1) ×ˢ Icc 0 T
    have hK : IsCompact K := isCompact_Icc.prod isCompact_Icc
    have hcont : Continuous (fun p : ℝ × ℝ≥0 =>
        Real.exp (p.1 * (p.2 : ℝ))) :=
      Real.continuous_exp.comp
        (continuous_fst.mul (continuous_subtype_val.comp continuous_snd))
    have huc : UniformContinuousOn (fun p : ℝ × ℝ≥0 =>
        Real.exp (p.1 * (p.2 : ℝ))) K :=
      hK.uniformContinuousOn_of_continuous hcont.continuousOn
    obtain ⟨δ, hδ, hδworks⟩ :=
      Metric.uniformContinuousOn_iff.mp huc ε hε
    filter_upwards [hnear, Metric.tendsto_nhds.mp hlambda δ hδ] with i hi hdist
    intro t ht
    apply hδworks (lambda0, t)
      ⟨⟨by linarith, by linarith⟩, ht⟩ (lambda i, t)
      ⟨⟨hi.1.le, hi.2.le⟩, ht⟩
    rw [Prod.dist_eq, dist_self, max_eq_left dist_nonneg, dist_comm]
    exact hdist
  · refine ⟨Real.exp ((|lambda0| + 1) * (T : ℝ)), (Real.exp_pos _).le, ?_⟩
    filter_upwards [hnear] with i hi
    intro t ht
    rw [abs_of_pos (Real.exp_pos _)]
    apply Real.exp_le_exp.mpr
    have hdiff : |lambda i - lambda0| < 1 := by
      rw [abs_lt]
      constructor <;> linarith [hi.1, hi.2]
    have habs : |lambda i| ≤ |lambda0| + 1 := by
      calc
        |lambda i| = |lambda0 + (lambda i - lambda0)| := by ring_nf
        _ ≤ |lambda0| + |lambda i - lambda0| := abs_add_le _ _
        _ ≤ |lambda0| + 1 := add_le_add_right hdiff.le _
    calc
      lambda i * (t : ℝ) ≤ |lambda i| * (t : ℝ) :=
        mul_le_mul_of_nonneg_right (le_abs_self _) t.coe_nonneg
      _ ≤ (|lambda0| + 1) * (t : ℝ) :=
        mul_le_mul_of_nonneg_right habs t.coe_nonneg
      _ ≤ (|lambda0| + 1) * (T : ℝ) :=
        mul_le_mul_of_nonneg_left (by exact_mod_cast ht.2) (by positivity)

namespace WeightedSobolev

variable {d : ℕ} {D : Set (Space d)} (W : Weight D) (hd : 0 < d)
  (ho : IsOpen D) (hb : Bornology.IsBounded D) (hc : Convex ℝ D) (hn : D.Nonempty)
  {U : Space d → ℝ} {L : ℝ≥0} (hL : LipschitzOnWith L U D) (hUc : ConvexOn ℝ D U)
  (hw : ∀ᵐ x ∂volume.restrict D, (W.density x : ℝ) = Real.exp (-U x))
variable [CompactSpace (closure D)] [IsFiniteMeasure (volume.restrict D)]

/-- Fixed-domain Neumann heat preserves uniform convergence of continuous
initial data, uniformly over any chosen time set, after multiplication by a
uniformly convergent bounded scalar factor. -/
theorem continuousNeumannHeat_scaled_tendstoUniformlyOn
    {I : Type*} {l : Filter I} {S : Set ℝ≥0}
    {a : I → ℝ≥0 → ℝ} {a0 : ℝ≥0 → ℝ}
    {f : I → C(closure D, ℝ)} {g : C(closure D, ℝ)}
    (ha : TendstoUniformlyOn a a0 l S) (hf : Tendsto f l (𝓝 g))
    (hbound : ∃ A : ℝ, 0 ≤ A ∧ ∀ᶠ i in l, ∀ t ∈ S, |a i t| ≤ A) :
    TendstoUniformlyOn
      (fun i t => a i t •
        continuousNeumannHeat W hd ho hb hc hn hL hUc hw t (f i))
      (fun t => a0 t •
        continuousNeumannHeat W hd ho hb hc hn hL hUc hw t g) l S := by
  apply HotSpots.tendstoUniformlyOn_smul_contraction
    (fun t => continuousNeumannHeat W hd ho hb hc hn hL hUc hw t)
    (fun t h => continuousNeumannHeat_norm_le W hd ho hb hc hn hL hUc hw t h)
    ha hf hbound

/-- The exact fixed-domain heat-transfer statement with the eigenvalue
prefactor used for first eigenfunctions. -/
theorem continuousNeumannHeat_exp_tendstoUniformlyOn
    {I : Type*} {l : Filter I} {lambda : I → ℝ} {lambda0 : ℝ}
    {f : I → C(closure D, ℝ)} {g : C(closure D, ℝ)}
    (hlambda : Tendsto lambda l (𝓝 lambda0)) (hf : Tendsto f l (𝓝 g))
    (T : ℝ≥0) :
    TendstoUniformlyOn
      (fun i (t : ℝ≥0) => Real.exp (lambda i * (t : ℝ)) •
        continuousNeumannHeat W hd ho hb hc hn hL hUc hw t (f i))
      (fun (t : ℝ≥0) => Real.exp (lambda0 * (t : ℝ)) •
        continuousNeumannHeat W hd ho hb hc hn hL hUc hw t g)
      l (Icc 0 T) := by
  obtain ⟨ha, hbound⟩ := HotSpots.exp_mul_time_tendstoUniformlyOn hlambda T
  exact continuousNeumannHeat_scaled_tendstoUniformlyOn
    W hd ho hb hc hn hL hUc hw ha hf hbound

end WeightedSobolev
end HotSpots
