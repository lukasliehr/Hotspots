import HotSpots.Spectrum.Forms.WeightedEigenfunctionBridge
import HotSpots.Sobolev.WeakGradient.ZeroGradient

/-! Weighted eigenvalue identities, the zero eigenspace, and both signs. -/

noncomputable section
set_option autoImplicit false
open MeasureTheory Set Filter

namespace HotSpots.Weighted.IsEigenfunction

variable {d : ℕ} {K : Set (Space d)} {w : BoundedWeight (volume.restrict K)}
  {μ ν : ℝ} {u v : Space d → ℝ}

theorem eigenvalue_nonneg (hu : IsEigenfunction w μ u) : 0 ≤ μ := by
  obtain ⟨z, hz, _⟩ := (WeightedSobolev.isEigenfunction_iff w).mp hu
  exact WeightedSobolev.form_eigenvalue_nonneg w hz

theorem integral_eq_zero [IsFiniteMeasure (volume.restrict K)]
    (hu : IsEigenfunction w μ u) (hμ : μ ≠ 0) : (∫ x, u x ∂w.measure) = 0 := by
  obtain ⟨_, Du, _, hweak⟩ := hu
  have h := hweak (fun _ => 1) (fun _ => 0) (hasH1Gradient_const K 1)
  simp only [inner_zero_right, integral_zero, mul_one] at h
  exact (mul_eq_zero.mp h.symm).resolve_left hμ

theorem orthogonal (hu : IsEigenfunction w μ u) (hv : IsEigenfunction w ν v) (hne : μ ≠ ν) :
    (∫ x, u x * v x ∂w.measure) = 0 := by
  obtain ⟨_, Du, hDu, hwu⟩ := hu
  obtain ⟨_, Dv, hDv, hwv⟩ := hv
  have heq : μ * (∫ x, u x * v x ∂w.measure) = ν * (∫ x, u x * v x ∂w.measure) := by
    calc
      _ = ∫ x, inner ℝ (Du x) (Dv x) ∂w.measure := (hwu v Dv hDv).symm
      _ = ∫ x, inner ℝ (Dv x) (Du x) ∂w.measure := by
        apply integral_congr_ae
        exact Eventually.of_forall fun _ => real_inner_comm _ _
      _ = ν * (∫ x, v x * u x ∂w.measure) := hwv u Du hDu
      _ = _ := by simp only [mul_comm]
  have hz : (μ - ν) * (∫ x, u x * v x ∂w.measure) = 0 := by nlinarith [heq]
  exact (mul_eq_zero.mp hz).resolve_left (sub_ne_zero.mpr hne)

theorem zero_iff_constant (hK : IsOpen K) (hc : IsPreconnected K)
    [IsFiniteMeasure (volume.restrict K)] :
    IsEigenfunction w 0 u ↔
      (0 < ∫ x, (u x) ^ 2 ∂w.measure) ∧ ∃ c : ℝ, u =ᵐ[w.measure] (fun _ => c) := by
  constructor
  · intro hu
    obtain ⟨z, hz, hzu⟩ := (WeightedSobolev.isEigenfunction_iff w).mp hu
    have hE : WeightedSobolev.energy w z z = 0 := by
      rw [← WeightedSobolev.variational_energy, hz.2 z, zero_mul]
    obtain ⟨c, hzc⟩ := (WeightedSobolev.energy_eq_zero_iff_constant w hK hc z).mp hE
    exact ⟨hu.1, c, hzu.symm.trans hzc⟩
  · rintro ⟨hpos, c, huc⟩
    have hbase : u =ᵐ[volume.restrict K] (fun _ => c) := w.ae_iff.mp huc
    refine ⟨hpos, (fun _ => 0), (hasH1Gradient_const K c).congr hbase.symm .rfl, ?_⟩
    intro v Dv _
    simp only [inner_zero_left, integral_zero, zero_mul]

theorem not_ae_zero (hu : IsEigenfunction w μ u) : ¬ u =ᵐ[w.measure] (fun _ => 0) := by
  intro hz
  have hi : (∫ x, (u x) ^ 2 ∂w.measure) = 0 := by
    calc
      _ = ∫ x, (0 : ℝ) ∂w.measure := integral_congr_ae (hz.mono fun x hx => by simp [hx])
      _ = 0 := integral_zero _ _
  exact (ne_of_gt hu.1) hi

/-- Both signs occur even without continuity of the chosen representative. -/
theorem exists_pos_neg (hK : MeasurableSet K) [IsFiniteMeasure (volume.restrict K)]
    (hu : IsEigenfunction w μ u) (hμ : μ ≠ 0) :
    (∃ x ∈ K, 0 < u x) ∧ (∃ x ∈ K, u x < 0) := by
  have hmem : ∀ᵐ x ∂w.measure, x ∈ K := w.ae_iff.mpr (ae_restrict_mem hK)
  have hi : Integrable u w.measure :=
    (w.memLp_iff.mpr hu.2.choose_spec.1.1).integrable (by norm_num)
  have hmean := hu.integral_eq_zero hμ
  constructor
  · by_contra h
    push Not at h
    have hnonneg : 0 ≤ᵐ[w.measure] (fun x => -u x) := by
      filter_upwards [hmem] with x hx
      exact neg_nonneg.mpr (h x hx)
    have hzneg : (fun x => -u x) =ᵐ[w.measure] 0 :=
      (integral_eq_zero_iff_of_nonneg_ae hnonneg hi.neg).mp (by rw [integral_neg, hmean, neg_zero])
    apply hu.not_ae_zero
    filter_upwards [hzneg] with x hx
    exact neg_eq_zero.mp hx
  · by_contra h
    push Not at h
    have hnonneg : 0 ≤ᵐ[w.measure] u := by
      filter_upwards [hmem] with x hx
      exact h x hx
    exact hu.not_ae_zero ((integral_eq_zero_iff_of_nonneg_ae hnonneg hi).mp hmean)

end HotSpots.Weighted.IsEigenfunction
