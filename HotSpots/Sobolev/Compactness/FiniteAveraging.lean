import HotSpots.Sobolev.Compactness.FiniteMean

/-! The actual finite-cell averaging operator on L² of a finite measure. -/

noncomputable section
set_option autoImplicit false
open MeasureTheory Set Filter
open scoped Topology

namespace HotSpots.FiniteAveraging

variable {α ι : Type*} [MeasurableSpace α] (μ : Measure α) [IsFiniteMeasure μ]

omit [IsFiniteMeasure μ] in
theorem coe_sum_ae {E : Type*} [NormedAddCommGroup E] (s : Finset ι) (f : ι → Lp E 2 μ) :
    (fun x => (∑ i ∈ s, f i : Lp E 2 μ) x) =ᵐ[μ] (fun x => ∑ i ∈ s, f i x) := by
  classical
  induction s using Finset.induction_on with
  | empty =>
    filter_upwards [Lp.coeFn_zero (E := E) (p := 2) (μ := μ)] with x hx
    simpa only [Finset.sum_empty, Pi.zero_apply] using hx
  | insert i s hi ih =>
    simp only [Finset.sum_insert hi]
    filter_upwards [Lp.coeFn_add (f i) (∑ j ∈ s, f j), ih] with x hx hy
    rw [hx]
    change f i x + (∑ j ∈ s, f j) x = _
    rw [hy]

theorem mean_square_bound {f : α → ℝ} (hf : MemLp f 2 μ) :
    μ.real univ * (FiniteMean.mean μ f) ^ 2 ≤ ∫ x, (f x) ^ 2 ∂μ := by
  by_cases hm : μ.real univ = 0
  · rw [hm, zero_mul]
    exact integral_nonneg fun _ => sq_nonneg _
  · have hi : (∫ x, f x ∂μ) = μ.real univ * FiniteMean.mean μ f := by
      unfold FiniteMean.mean
      field_simp
    have he := FiniteMean.integral_sub_const_sq μ hf (FiniteMean.mean μ f)
    rw [hi] at he
    have hn : 0 ≤ ∫ x, (f x - FiniteMean.mean μ f) ^ 2 ∂μ := integral_nonneg fun _ => sq_nonneg _
    nlinarith

variable [Fintype ι] (S : ι → Set α) (hS : ∀ i, MeasurableSet (S i))

def indicator (i : ι) : Lp ℝ 2 μ :=
  ((memLp_const (1 : ℝ)).indicator (hS i)).toLp ((S i).indicator (fun _ : α => 1))

omit [Fintype ι] in
theorem indicator_ae (i : ι) : indicator μ S hS i =ᵐ[μ] ((S i).indicator (fun _ : α => (1 : ℝ))) :=
  ((memLp_const (1 : ℝ)).indicator (hS i)).coeFn_toLp

def cellAverage (i : ι) : Lp ℝ 2 μ →L[ℝ] ℝ :=
  (FiniteMean.average (μ.restrict (S i))).comp (LpToLpRestrictCLM α ℝ ℝ μ 2 (S i))

omit [Fintype ι] in
theorem cellAverage_apply (i : ι) (f : Lp ℝ 2 μ) :
    cellAverage μ S i f = FiniteMean.mean (μ.restrict (S i)) f :=
  FiniteMean.average_toLp _ ((Lp.memLp f).restrict (S i))

def averaging : Lp ℝ 2 μ →L[ℝ] Lp ℝ 2 μ :=
  ∑ i, (cellAverage μ S i).smulRight (indicator μ S hS i)

theorem averaging_apply (f : Lp ℝ 2 μ) :
    averaging μ S hS f = ∑ i, cellAverage μ S i f • indicator μ S hS i := by
  simp [averaging]

omit [Fintype ι] in
theorem term_ae (i : ι) (f : Lp ℝ 2 μ) :
    cellAverage μ S i f • indicator μ S hS i =ᵐ[μ]
      (S i).indicator (fun _ => FiniteMean.mean (μ.restrict (S i)) f) := by
  filter_upwards [Lp.coeFn_smul (cellAverage μ S i f) (indicator μ S hS i),
    indicator_ae μ S hS i] with x hs hi
  rw [hs, Pi.smul_apply, hi, cellAverage_apply]
  by_cases hx : x ∈ S i <;> simp [hx]

theorem averaging_ae (f : Lp ℝ 2 μ) : averaging μ S hS f =ᵐ[μ]
    (fun x => ∑ i, (S i).indicator (fun _ => FiniteMean.mean (μ.restrict (S i)) f) x) := by
  have heq : averaging μ S hS f = ∑ i, cellAverage μ S i f • indicator μ S hS i := by
    simp [averaging]
  rw [heq]
  apply (coe_sum_ae μ Finset.univ _).trans
  have h := ae_all_iff.mpr (fun i => term_ae μ S hS i f)
  filter_upwards [h] with x hx
  exact Finset.sum_congr rfl fun i _ => hx i

theorem averaging_on_cell (hdis : Pairwise fun i j => Disjoint (S i) (S j))
    (f : Lp ℝ 2 μ) (i : ι) :
    averaging μ S hS f =ᵐ[μ.restrict (S i)]
      (fun _ => FiniteMean.mean (μ.restrict (S i)) f) := by
  classical
  filter_upwards [ae_restrict_of_ae (averaging_ae μ S hS f), ae_restrict_mem (hS i)] with x hx hxi
  rw [hx]
  rw [Finset.sum_eq_single i]
  · exact indicator_of_mem hxi _
  · intro j _ hji
    apply indicator_of_notMem
    intro hxj
    exact (disjoint_left.mp (hdis hji)) hxj hxi
  · simp

omit [IsFiniteMeasure μ] in
include hS in
theorem integral_partition {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (hdis : Pairwise fun i j => Disjoint (S i) (S j))
    (hcover : ∀ᵐ x ∂μ, ∃ i, x ∈ S i) {f : α → E} (hf : Integrable f μ) :
    (∫ x, f x ∂μ) = ∑ i, ∫ x in S i, f x ∂μ := by
  calc
    _ = ∫ x in ⋃ i, S i, f x ∂μ := by
      symm
      apply setIntegral_eq_integral_of_ae_compl_eq_zero
      filter_upwards [hcover] with x hx
      exact fun hn => False.elim (hn (mem_iUnion.mpr hx))
    _ = _ := integral_iUnion_fintype hS hdis (fun i => hf.restrict)

theorem norm_averaging_sq (hdis : Pairwise fun i j => Disjoint (S i) (S j))
    (hcover : ∀ᵐ x ∂μ, ∃ i, x ∈ S i) (f : Lp ℝ 2 μ) :
    ‖averaging μ S hS f‖ ^ 2 =
      ∑ i, (μ.restrict (S i)).real univ * (FiniteMean.mean (μ.restrict (S i)) f) ^ 2 := by
  rw [BoundedWeight.l2_norm_sq_integral,
    integral_partition μ S hS hdis hcover (Lp.memLp (averaging μ S hS f)).norm.integrable_sq]
  apply Finset.sum_congr rfl
  intro i _
  calc
    _ = ∫ _x in S i, (FiniteMean.mean (μ.restrict (S i)) f) ^ 2 ∂μ := by
      apply integral_congr_ae
      filter_upwards [averaging_on_cell μ S hS hdis f i] with x hx
      rw [hx, Real.norm_eq_abs, sq_abs]
    _ = _ := by rw [integral_const, smul_eq_mul]

theorem norm_error_sq (hdis : Pairwise fun i j => Disjoint (S i) (S j))
    (hcover : ∀ᵐ x ∂μ, ∃ i, x ∈ S i) (f : Lp ℝ 2 μ) :
    ‖f - averaging μ S hS f‖ ^ 2 =
      ∑ i, ∫ x in S i, (f x - FiniteMean.mean (μ.restrict (S i)) f) ^ 2 ∂μ := by
  rw [BoundedWeight.l2_norm_sq_integral,
    integral_partition μ S hS hdis hcover (Lp.memLp (f - averaging μ S hS f)).norm.integrable_sq]
  apply Finset.sum_congr rfl
  intro i _
  apply integral_congr_ae
  filter_upwards [ae_restrict_of_ae (Lp.coeFn_sub f (averaging μ S hS f)),
    averaging_on_cell μ S hS hdis f i] with x hs hx
  rw [hs, Pi.sub_apply, hx, Real.norm_eq_abs, sq_abs]

theorem norm_averaging_le (hdis : Pairwise fun i j => Disjoint (S i) (S j))
    (hcover : ∀ᵐ x ∂μ, ∃ i, x ∈ S i) (f : Lp ℝ 2 μ) : ‖averaging μ S hS f‖ ≤ ‖f‖ := by
  apply (sq_le_sq₀ (norm_nonneg _) (norm_nonneg _)).mp
  rw [norm_averaging_sq μ S hS hdis hcover, BoundedWeight.l2_norm_sq_integral,
    integral_partition μ S hS hdis hcover (Lp.memLp f).norm.integrable_sq]
  apply Finset.sum_le_sum
  intro i _
  simpa only [Real.norm_eq_abs, sq_abs] using mean_square_bound (μ.restrict (S i)) ((Lp.memLp f).restrict (S i))

theorem averaging_norm_le_one (hdis : Pairwise fun i j => Disjoint (S i) (S j))
    (hcover : ∀ᵐ x ∂μ, ∃ i, x ∈ S i) : ‖averaging μ S hS‖ ≤ 1 := by
  apply ContinuousLinearMap.opNorm_le_bound _ zero_le_one
  intro f
  simpa only [one_mul] using norm_averaging_le μ S hS hdis hcover f

theorem averaging_mem_span (f : Lp ℝ 2 μ) :
    averaging μ S hS f ∈ Submodule.span ℝ (range (indicator μ S hS)) := by
  rw [averaging_apply]
  apply Submodule.sum_mem
  intro i _
  exact Submodule.smul_mem _ _ (Submodule.subset_span ⟨i, rfl⟩)

theorem averaging_finiteDimensional_span :
    FiniteDimensional ℝ (Submodule.span ℝ (range (indicator μ S hS))) :=
  FiniteDimensional.span_of_finite ℝ (Set.finite_range _)

theorem averaging_isCompactOperator : IsCompactOperator (averaging μ S hS) := by
  change averaging μ S hS ∈ compactOperator (RingHom.id ℝ) (Lp ℝ 2 μ) (Lp ℝ 2 μ)
  unfold averaging
  apply Submodule.sum_mem
  intro i _
  exact (isCompactOperator_of_locallyCompactSpace_dom (cellAverage μ S i)).clm_comp
    ((ContinuousLinearMap.id ℝ ℝ).smulRight (indicator μ S hS i))

end HotSpots.FiniteAveraging
