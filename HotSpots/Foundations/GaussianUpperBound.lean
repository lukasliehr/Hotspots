import HotSpots.Foundations.DirichletGaussianConcentration
import HotSpots.Foundations.DirichletHeatMajorant
import HotSpots.Foundations.NeumannDirichletMajorant

/-! The Gaussian estimate bounds every witness of the original signed ratio. -/
noncomputable section
set_option autoImplicit false
open MeasureTheory Set Filter
open scoped Topology NNReal
namespace HotSpots.GaussianUpper
open EuclideanHeat

def exponential (d : ℕ) (c : ℝ) : ℝ := Real.exp (c * ((d : ℝ) + 2) / (2 * d))
def bound (d : ℕ) (c : ℝ) : ℝ :=
  exponential d c / (1 - concentrationDelta d c * exponential d c)

theorem exponential_tendsto (c : ℝ) :
    Tendsto (fun d : ℕ => exponential d c) atTop (𝓝 (Real.exp (c / 2))) := by
  have hi : Tendsto (fun d : ℕ => (d : ℝ)⁻¹) atTop (𝓝 0) :=
    tendsto_inv_atTop_zero.comp tendsto_natCast_atTop_atTop
  have he : ∀ᶠ d : ℕ in atTop,
      c * ((d : ℝ) + 2) / (2 * d) = c / 2 + c * (d : ℝ)⁻¹ := by
    filter_upwards [eventually_gt_atTop 0] with d hd
    have hd0 : (d : ℝ) ≠ 0 := by exact_mod_cast hd.ne'
    field_simp
    <;> ring
  apply (Real.continuous_exp.continuousAt.tendsto.comp
    (show Tendsto (fun d : ℕ => c / 2 + c * (d : ℝ)⁻¹) atTop (𝓝 (c / 2)) by
      simpa using tendsto_const_nhds.add (tendsto_const_nhds.mul hi))).congr'
  exact he.mono fun d hd => congrArg Real.exp hd.symm

theorem delta_tendsto {c : ℝ} (hc : 1 < c) :
    Tendsto (fun d : ℕ => concentrationDelta d c) atTop (𝓝 0) := by
  have h := (tendsto_natCast_atTop_atTop : Tendsto (fun d : ℕ => (d : ℝ)) atTop atTop).const_mul_atTop_of_neg
    (neg_lt_zero.mpr (concentrationRate_pos hc))
  simpa only [concentrationDelta, Function.comp_def, neg_mul, mul_neg, mul_comm] using
    Real.tendsto_exp_atBot.comp h

theorem product_tendsto {c : ℝ} (hc : 1 < c) :
    Tendsto (fun d : ℕ => concentrationDelta d c * exponential d c) atTop (𝓝 0) := by
  simpa using (delta_tendsto hc).mul (exponential_tendsto c)

theorem eventually_admissible {c : ℝ} (hc : 1 < c) :
    ∀ᶠ d : ℕ in atTop, 2 ≤ d ∧ concentrationDelta d c * exponential d c < 1 := by
  exact (eventually_ge_atTop 2).and
    ((product_tendsto hc).eventually (eventually_lt_nhds zero_lt_one))

theorem bound_tendsto {c : ℝ} (hc : 1 < c) :
    Tendsto (fun d : ℕ => bound d c) atTop (𝓝 (Real.exp (c / 2))) := by
  have h := (exponential_tendsto c).div
    ((tendsto_const_nhds (x := (1 : ℝ))).sub (product_tendsto hc)) (by norm_num)
  simp only [sub_zero, div_one] at h
  convert h using 1
  funext d
  rfl

theorem eigenvalue_time_le {d : ℕ} {μ R c : ℝ} (hd : 0 < d) (hc : 1 < c)
    (hv : μ * R ^ 2 ≤ (d : ℝ) + 2) :
    μ * concentrationTime d c R ≤ c * ((d : ℝ) + 2) / (2 * d) := by
  have h := mul_le_mul_of_nonneg_right hv
    (show 0 ≤ c / (2 * (d : ℝ)) by positivity)
  calc
    _ = (μ * R ^ 2) * (c / (2 * d)) := by unfold concentrationTime; ring
    _ ≤ ((d : ℝ) + 2) * (c / (2 * d)) := h
    _ = _ := by ring

theorem source_ratio_le {d : ℕ} {D : Set (Space d)} (hd2 : 2 ≤ d)
    (hD : IsBoundedConvexDomain D) {μ : ℝ} {ψ : Space d → ℝ}
    (hψ : IsFirstNeumannEigenfunction D μ ψ) (hcont : ContinuousOn ψ (closure D))
    {c : ℝ} (hc : 1 < c)
    (hsmall : concentrationDelta d c * exponential d c < 1) : HS D ψ ≤ bound d c := by
  have hd : 0 < d := by omega
  letI : IsFiniteMeasure (volume.restrict D) :=
    ⟨by simpa using hD.2.2.1.measure_lt_top (μ := volume)⟩
  let W := OrdinaryNeumann.weight D
  have hvalue : μ = VolumeInertia.firstNeumannValue hd hD.2.1 hD.2.2.1 hD.2.2.2 hD.1 :=
    OrdinaryNeumann.first_value_eq hd hD.2.1 hD.2.2.1 hD.2.2.2 hD.1 hψ
  have hv : μ * VolumeInertia.equalVolumeRadius D ^ 2 ≤ (d : ℝ) + 2 := by
    rw [hvalue]
    exact VolumeInertia.volume_inertia_bound hd hD.2.1 hD.2.2.1 hD.2.2.2 hD.1
  have hT := concentrationTime_pos hd hc
    (VolumeInertia.equalVolumeRadius_pos hd hD.2.1 hD.2.2.1 hD.1)
  have hE : Real.exp (μ * ((concentrationTime d c (VolumeInertia.equalVolumeRadius D)).toNNReal : ℝ)) ≤
      exponential d c := by
    rw [Real.coe_toNNReal _ hT.le]
    exact Real.exp_le_exp.mpr (eigenvalue_time_le hd hc hv)
  have hbound := Dirichlet.solution_bound_from_heat_weaken W hd hD.2.1 hD.2.2.1 hD.2.2.2 hD.1
    μ hψ.1.le (Dirichlet.source_first_dirichlet_gap hd2 hD hψ)
    (concentrationTime d c (VolumeInertia.equalVolumeRadius D)).toNNReal
    (Real.toNNReal_pos.mpr hT) (concentrationDelta d c) (exponential d c)
    (concentrationDelta_bounds hd hc).1.le (Dirichlet.gaussian_concentration hd hD hc) hE hsmall
  exact Dirichlet.source_ratio_le_of_subcritical_bound hd2 hD hψ hcont (W.ae_iff.mp hbound)

theorem ratio_set_bddAbove {d : ℕ} (hd2 : 2 ≤ d) {c : ℝ} (hc : 1 < c)
    (hsmall : concentrationDelta d c * exponential d c < 1) :
    BddAbove (convexHotSpotsRatios d) := by
  refine ⟨bound d c, ?_⟩
  rintro r ⟨D, μ, ψ, hD, hψ, hcont, rfl⟩
  exact source_ratio_le hd2 hD hψ hcont hc hsmall

theorem supremum_bounds {d : ℕ} (hd2 : 2 ≤ d) {c : ℝ} (hc : 1 < c)
    (hsmall : concentrationDelta d c * exponential d c < 1) :
    1 ≤ C_cvx d ∧ C_cvx d ≤ bound d c := by
  refine ⟨le_csSup (ratio_set_bddAbove hd2 hc hsmall) (one_mem_convexHotSpotsRatios (by omega)), ?_⟩
  apply csSup_le (convexHotSpotsRatios_nonempty (by omega))
  rintro r ⟨D, μ, ψ, hD, hψ, hcont, rfl⟩
  exact source_ratio_le hd2 hD hψ hcont hc hsmall

theorem eventually_supremum_bounds {c : ℝ} (hc : 1 < c) :
    ∀ᶠ d : ℕ in atTop, BddAbove (convexHotSpotsRatios d) ∧ 1 ≤ C_cvx d ∧ C_cvx d ≤ bound d c := by
  filter_upwards [eventually_admissible hc] with d hd
  exact ⟨ratio_set_bddAbove hd.1 hc hd.2, supremum_bounds hd.1 hc hd.2⟩

end HotSpots.GaussianUpper
