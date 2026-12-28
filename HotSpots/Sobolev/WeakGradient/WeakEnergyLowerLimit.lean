import HotSpots.Sobolev.WeakGradient.DensityPerturbation

/-! Weak Hilbert lower semicontinuity with an extended-real lower limit.
The affine supporting bound for the squared norm avoids a finite-liminf
assumption and therefore includes infinite limiting energies. -/

noncomputable section
set_option autoImplicit false
open MeasureTheory Set Filter
open scoped Topology NNReal ENNReal

namespace HotSpots

namespace HilbertLimit

variable {H ι : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
  {l : Filter ι} [NeBot l]

/-- The usual Hilbert weak convergence, expressed by all inner-product tests. -/
def WeaklyTendsto (f : ι → H) (u : H) (l : Filter ι) : Prop :=
  ∀ v : H, Tendsto (fun i => inner ℝ v (f i)) l (𝓝 (inner ℝ v u))

omit [NeBot l] in
theorem weaklyTendsto_of_weakSpace {f : ι → H} {u : H}
    (hw : Tendsto (fun i => toWeakSpace ℝ H (f i)) l (𝓝 (toWeakSpace ℝ H u))) :
    WeaklyTendsto f u l := by
  intro v
  have hc : Continuous (fun z : WeakSpace ℝ H => inner ℝ v ((toWeakSpace ℝ H).symm z)) :=
    WeakBilin.eval_continuous (topDualPairing ℝ H).flip (innerSL ℝ v)
  exact (hc.tendsto (toWeakSpace ℝ H u)).comp hw

theorem lower_energy {f : ι → H} {u : H} {δ E : ι → ℝ}
    (hw : WeaklyTendsto f u l) (hd : Tendsto δ l (𝓝 0))
    (hE : ∀ᶠ i in l, (1 - δ i) * ‖f i‖ ^ 2 ≤ E i) :
    ENNReal.ofReal (‖u‖ ^ 2) ≤ liminf (fun i => ENNReal.ofReal (E i)) l := by
  have hi : Tendsto (fun i => inner ℝ u (f i)) l (𝓝 (‖u‖ ^ 2)) := by
    simpa only [real_inner_self_eq_norm_sq] using hw u
  have ha : Tendsto (fun i => (1 - δ i) * (2 * inner ℝ u (f i) - ‖u‖ ^ 2))
      l (𝓝 (‖u‖ ^ 2)) := by
    have h := ((tendsto_const_nhds (x := (1 : ℝ))).sub hd).mul
      (((tendsto_const_nhds (x := (2 : ℝ))).mul hi).sub (tendsto_const_nhds (x := ‖u‖ ^ 2)))
    simpa only [sub_zero, one_mul, two_mul, add_sub_cancel_right] using h
  have hea := ENNReal.continuous_ofReal.continuousAt.tendsto.comp ha
  rw [← hea.liminf_eq]
  refine liminf_le_liminf ?_ (by isBoundedDefault) (by isBoundedDefault)
  filter_upwards [hE, hd.eventually (gt_mem_nhds (by norm_num : (0 : ℝ) < 1))] with i hEi hdi
  apply ENNReal.ofReal_le_ofReal
  apply le_trans _ hEi
  apply mul_le_mul_of_nonneg_left _ (by linarith : 0 ≤ 1 - δ i)
  have hs := norm_sub_sq_real u (f i)
  nlinarith [sq_nonneg ‖u - f i‖]

end HilbertLimit

namespace DensityPerturbation

variable {α E ι : Type*} [MeasurableSpace α] {μ : Measure α}
  [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  {l : Filter ι} [NeBot l]
  (r : ι → α → ℝ≥0) (hr : ∀ i, AEMeasurable (r i) μ) {δ : ι → ℝ}
  (hd : Tendsto δ l (𝓝 0))
  (hclose : ∀ᶠ i in l, 0 ≤ δ i ∧ ∀ᵐ x ∂μ, |(r i x : ℝ) - 1| ≤ δ i)

include hr hd hclose in
theorem weak_energy_liminf {G : ι → Lp E 2 μ} {g : Lp E 2 μ}
    (hw : HilbertLimit.WeaklyTendsto G g l) :
    ENNReal.ofReal (∫ x, ‖g x‖ ^ 2 ∂μ) ≤
      liminf (fun i => ENNReal.ofReal (∫ x, ‖G i x‖ ^ 2 ∂measure (μ := μ) (r i))) l := by
  rw [← BoundedWeight.l2_norm_sq_integral]
  apply HilbertLimit.lower_energy hw hd
  filter_upwards [hclose] with i hi
  exact (l2_square_comparison (r i) (hr i) hi.1 hi.2 (G i)).1

include hr hd hclose in
theorem weak_energy_lintegral {G : ι → Lp E 2 μ} {g : Lp E 2 μ}
    (hw : HilbertLimit.WeaklyTendsto G g l) :
    (∫⁻ x, ENNReal.ofReal (‖g x‖ ^ 2) ∂μ) ≤
      liminf (fun i => ∫⁻ x, ENNReal.ofReal (‖G i x‖ ^ 2) ∂measure (μ := μ) (r i)) l := by
  have he : (fun i => ENNReal.ofReal (∫ x, ‖G i x‖ ^ 2 ∂measure (μ := μ) (r i))) =ᶠ[l]
      (fun i => ∫⁻ x, ENNReal.ofReal (‖G i x‖ ^ 2) ∂measure (μ := μ) (r i)) := by
    filter_upwards [hclose] with i hi
    exact ofReal_integral_eq_lintegral_ofReal
      (integrable_changed (r i) (hr i) hi.1 hi.2 (Lp.memLp (G i)).norm.integrable_sq)
      (Eventually.of_forall fun _ => sq_nonneg _)
  rw [← liminf_congr he, ← ofReal_integral_eq_lintegral_ofReal (Lp.memLp g).norm.integrable_sq
    (Eventually.of_forall fun _ => sq_nonneg _)]
  exact weak_energy_liminf r hr hd hclose hw

include hr hd hclose in
theorem weak_energy_liminf_of_weakSpace {G : ι → Lp E 2 μ} {g : Lp E 2 μ}
    (hw : Tendsto (fun i => toWeakSpace ℝ (Lp E 2 μ) (G i)) l
      (𝓝 (toWeakSpace ℝ (Lp E 2 μ) g))) :
    (∫⁻ x, ENNReal.ofReal (‖g x‖ ^ 2) ∂μ) ≤
      liminf (fun i => ∫⁻ x, ENNReal.ofReal (‖G i x‖ ^ 2) ∂measure (μ := μ) (r i)) l :=
  weak_energy_lintegral r hr hd hclose (HilbertLimit.weaklyTendsto_of_weakSpace hw)

end DensityPerturbation
end HotSpots
