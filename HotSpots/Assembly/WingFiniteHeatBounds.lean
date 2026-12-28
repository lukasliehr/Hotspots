import HotSpots.Wings.BoundaryHeat.WingHeatOperator

/-! Strict limiting heat inequalities survive at a finite wing parameter. -/
noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1200000
open MeasureTheory Set Filter Metric
open scoped NNReal Topology

namespace HotSpots.Wing
local instance finiteWingHeatCompact (n : ℕ) (m : ℝ) : CompactSpace (closure (domain n m)) :=
  isCompact_iff_compactSpace.mp (domain_bounded n m).isCompact_closure

def rescaledHeat {n : ℕ} {m : ℝ} (hn : 0 < n) (hm : 0 < m)
    (lam : ℝ) (f : C(closure (domain n m), ℝ)) (t : ℝ≥0) : C(closure (domain n m), ℝ) :=
  Real.exp (lam * (t : ℝ)) • heat hn hm t f

theorem rescaledHeat_early_bound {n : ℕ} {m : ℝ} (hn : 0 < n) (hm : 0 < m)
    {lam : ℝ} (hlam : 0 ≤ lam) {f : C(closure (domain n m), ℝ)}
    (hf : ∀ x, f x ≤ 1) {δ t : ℝ≥0} (ht : t ≤ δ) (x : closure (domain n m)) :
    rescaledHeat hn hm lam f t x ≤ Real.exp (lam * (δ : ℝ)) := by
  have hheat := heat_order hn hm t f (ContinuousMap.const _ 1) hf x
  rw [heat_const] at hheat
  change heat hn hm t f x ≤ 1 at hheat
  change Real.exp (lam * (t : ℝ)) * heat hn hm t f x ≤ _
  calc
    _ ≤ Real.exp (lam * (t : ℝ)) * 1 :=
      mul_le_mul_of_nonneg_left hheat (Real.exp_pos _).le
    _ ≤ Real.exp (lam * (δ : ℝ)) := by
      rw [mul_one]
      exact Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left (by exact_mod_cast ht) hlam)

theorem finite_heat_bounds {n : ℕ} {m : ℝ} (hn : 0 < n) (hm : 0 < m)
    {I : Type*} {l : Filter I} {lam : I → ℝ} {lam0 : ℝ}
    {f : I → C(closure (domain n m), ℝ)} {phi : C(closure (domain n m), ℝ)}
    {δ T : ℝ≥0} (hδT : δ ≤ T) (hlam0 : 0 ≤ lam0)
    (hlam : Tendsto lam l (𝓝 lam0))
    (hpos : ∀ᶠ i in l, 0 ≤ lam i)
    (hinit : ∀ᶠ i in l, ∀ x, f i x ≤ 1)
    (hlim : TendstoUniformlyOn (fun i => rescaledHeat hn hm (lam i) (f i))
      (rescaledHeat hn hm lam0 phi) l (Icc 0 T))
    {b : ℝ} (hb : 0 ≤ b) (hsmall : Real.exp (lam0 * (T : ℝ)) * b < 1)
    (hcold : ∀ t ∈ Icc δ T, ∀ x : closure (domain n m),
      (x : Space (n + 1)) ∈ frontier (domain n m) → |heat hn hm t phi x| ≤ b)
    (a : closure (domain n m)) {r : ℝ}
    (hhot : r < Real.exp (lam0 * ((T : ℝ) - δ)) * heat hn hm T phi a) :
    ∀ᶠ i in l,
      (∀ t ∈ Icc 0 T, ∀ x : closure (domain n m),
        (x : Space (n + 1)) ∈ frontier (domain n m) →
        rescaledHeat hn hm (lam i) (f i) t x ≤ Real.exp (lam i * (δ : ℝ))) ∧
      r < rescaledHeat hn hm (lam i) (f i) T a / Real.exp (lam i * (δ : ℝ)) := by
  let c := Real.exp (lam0 * (T : ℝ)) * b
  have hc : c < 1 := hsmall
  have hε : 0 < (1 - c) / 2 := by linarith
  have hcold0 : ∀ t ∈ Icc δ T, ∀ x : closure (domain n m),
      (x : Space (n + 1)) ∈ frontier (domain n m) →
      rescaledHeat hn hm lam0 phi t x ≤ c := by
    intro t ht x hx
    change Real.exp (lam0 * (t : ℝ)) * heat hn hm t phi x ≤ c
    have htT : (t : ℝ) ≤ T := by exact_mod_cast ht.2
    exact (mul_le_mul_of_nonneg_left ((le_abs_self _).trans (hcold t ht x hx))
      (Real.exp_pos _).le).trans
      (mul_le_mul_of_nonneg_right (Real.exp_le_exp.mpr
        (mul_le_mul_of_nonneg_left htT hlam0)) hb)
  have heval : Tendsto (fun i => rescaledHeat hn hm (lam i) (f i) T a) l
      (𝓝 (rescaledHeat hn hm lam0 phi T a)) :=
    ((continuous_eval_const a).tendsto _).comp (hlim.tendsto_at ⟨zero_le, le_rfl⟩)
  have hexp := (Real.continuous_exp.tendsto (lam0 * (δ : ℝ))).comp (hlam.mul_const (δ : ℝ))
  have hquot := heval.div hexp (Real.exp_ne_zero _)
  have heq : rescaledHeat hn hm lam0 phi T a / Real.exp (lam0 * (δ : ℝ)) =
      Real.exp (lam0 * ((T : ℝ) - δ)) * heat hn hm T phi a := by
    change (Real.exp (lam0 * (T : ℝ)) * heat hn hm T phi a) / _ = _
    rw [mul_div_right_comm, ← Real.exp_sub, ← mul_sub]
  rw [heq] at hquot
  filter_upwards [hpos, hinit, Metric.tendstoUniformlyOn_iff.mp hlim _ hε,
    hquot.eventually (lt_mem_nhds hhot)] with i hi hf herr hhot
  refine ⟨?_, hhot⟩
  intro t ht x hx
  by_cases htd : t ≤ δ
  · exact rescaledHeat_early_bound hn hm hi hf htd x
  · have hdt : δ ≤ t := (lt_of_not_ge htd).le
    have hdist := (ContinuousMap.dist_apply_le_dist
      (f := rescaledHeat hn hm lam0 phi t) (g := rescaledHeat hn hm (lam i) (f i) t) x).trans_lt
      (herr t ht)
    rw [Real.dist_eq] at hdist
    have hbnd := hcold0 t ⟨hdt, ht.2⟩ x hx
    have hExp : 1 ≤ Real.exp (lam i * (δ : ℝ)) :=
      Real.one_le_exp_iff.mpr (mul_nonneg hi δ.coe_nonneg)
    have := (abs_lt.mp hdist).1
    linarith

end HotSpots.Wing
