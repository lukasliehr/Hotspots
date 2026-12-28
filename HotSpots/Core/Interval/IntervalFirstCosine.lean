import HotSpots.Core.Interval.IntervalSpectralRealization
import HotSpots.Core.Interval.IntervalClassicalConverse
import HotSpots.Core.Interval.IntervalTranslation
import HotSpots.Core.Interval.IntervalSimplicity
import HotSpots.Core.Interval.SpectralVariance
import HotSpots.Wings.Transport.WeakTransport
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds

/-! Identification of the first unweighted Neumann state on an interval,
including its two signed endpoint extrema and the sharp variance bound. -/

noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 1000000
open MeasureTheory Set Filter
open scoped Topology ContDiff NNReal ENNReal

namespace HotSpots.Interval

open RealLine WeightedSobolev

def oneWeight {A : ℝ} (hA : 0 < A) : Weight (domain A) :=
  continuousWeight hA (fun _ => 1) (by fun_prop) (by intros; norm_num)

def firstValueOne {A : ℝ} (hA : 0 < A) : ℝ :=
  Variational.formValue (scalarMap (oneWeight hA))
    (neumannSpectrum hA (oneWeight hA)) 1

def firstVectorOne {A : ℝ} (hA : 0 < A) : graph (oneWeight hA) :=
  Variational.formVector (scalarMap (oneWeight hA))
    (neumannSpectrum hA (oneWeight hA)) 1

theorem firstValueOne_pos {A : ℝ} (hA : 0 < A) : 0 < firstValueOne hA :=
  neumann_first_positive hA (oneWeight hA)

theorem firstVectorOne_eigen {A : ℝ} (hA : 0 < A) :
    Variational.IsEigenfunction (scalarMap (oneWeight hA)) (firstValueOne hA)
      (firstVectorOne hA) := by
  exact Variational.formVector_eigen _ _ 1

/-- The elementary cosine solution, written as a value/flux pair so that it
can be compared directly with the representative obtained from the weak
equation. -/
def cosineFlux (A C κ : ℝ) :
    ClassicalFlux A (κ ^ 2) (fun _ => 1)
      (fun t => C • Real.cos (κ * t))
      (fun t => (-C * κ) • Real.sin (κ * t)) where
  value := fun t => C • Real.cos (κ * t)
  flux := fun t => (-C * κ) • Real.sin (κ * t)
  value_contDiff := by fun_prop
  flux_contDiff := by fun_prop
  value_ae := EventuallyEq.rfl
  flux_ae := by filter_upwards with t; ring
  value_derivative := by
    intro t _
    have h : HasDerivAt (fun s => C * Real.cos (κ * s))
        (-C * κ * Real.sin (κ * t)) t := by
      convert! ((Real.hasDerivAt_cos (κ * t)).comp t
        ((hasDerivAt_id t).const_mul κ)).const_mul C using 1 <;> ring
    simpa only [div_one, smul_eq_mul] using h.hasDerivWithinAt
  flux_derivative := by
    intro t _
    have h : HasDerivAt (fun s => -C * κ * Real.sin (κ * s))
        (-κ ^ 2 * (C * Real.cos (κ * t))) t := by
      convert! ((Real.hasDerivAt_sin (κ * t)).comp t
        ((hasDerivAt_id t).const_mul κ)).const_mul (-C * κ) using 1 <;> ring
    simpa only [one_mul, smul_eq_mul, mul_assoc] using h.hasDerivWithinAt

theorem cosineFlux_left (A C κ : ℝ) : (cosineFlux A C κ).value 0 = C := by
  simp [cosineFlux]

theorem cosineFlux_left_flux (A C κ : ℝ) : (cosineFlux A C κ).flux 0 = 0 := by
  simp [cosineFlux]

theorem cosineFlux_right_flux {A : ℝ} (hA : 0 < A) (C : ℝ) :
    (cosineFlux A C (Real.pi / A)).flux A = 0 := by
  simp [cosineFlux, hA.ne', Real.pi_ne_zero]

theorem cosine_weak_eigenfunction {A : ℝ} (hA : 0 < A) :
    Weighted.IsEigenfunction (oneWeight hA) ((Real.pi / A) ^ 2)
      (fun x => Real.cos ((Real.pi / A) * coordinate x)) := by
  let κ := Real.pi / A
  let c := cosineFlux A 1 κ
  have hcweak := c.hasWeakDerivative hA (by fun_prop)
    (fun _ _ => by norm_num)
  have hceq : NeumannEquation A (κ ^ 2) (fun _ => 1) c.value c.flux :=
    fun v h hv => c.weak_identity_of_neumann hA
      (cosineFlux_left_flux A 1 κ) (cosineFlux_right_flux hA 1) hv
  have hgrad : HasH1Gradient (domain A)
      (fun x => Real.cos (κ * coordinate x))
      (point ∘ (fun t => -κ * Real.sin (κ * t)) ∘ coordinate) := by
    simpa only [c, cosineFlux, one_mul, neg_mul, smul_eq_mul,
      Function.comp_def, domain] using
      (weakDerivative_iff_gradient.mp hcweak)
  refine ⟨?_, _, hgrad, ?_⟩
  · dsimp only [oneWeight]
    rw [continuousWeight_integral_ambient hA (fun _ => 1) (by fun_prop)
      (fun _ _ => by norm_num)]
    simp only [one_mul, point_coordinate]
    have hcos : Continuous (fun t : ℝ => Real.cos (κ * t)) := by fun_prop
    have hcont : Continuous (fun t : ℝ => Real.cos (κ * t) ^ 2) := hcos.pow 2
    have hint : Integrable (fun t => Real.cos (κ * t) ^ 2)
        (volume.restrict (Ioo (0 : ℝ) A)) :=
      (continuous_memLp_interval hcos.continuousOn).integrable_sq
    apply (integral_pos_iff_support_of_nonneg_ae (Eventually.of_forall fun _ => sq_nonneg _) hint).2
    rw [Measure.restrict_apply₀]
    · have hsub : Ioo (0 : ℝ) (A / 4) ⊆
          Function.support (fun t => Real.cos (κ * t) ^ 2) ∩ Ioo 0 A := by
        intro t ht
        have hκ : κ * t ∈ Ioo (-(Real.pi / 2)) (Real.pi / 2) := by
          dsimp only [κ]
          constructor
          · have hmul : 0 < (Real.pi / A) * t :=
              mul_pos (div_pos Real.pi_pos hA) ht.1
            linarith [Real.pi_pos]
          · calc
              (Real.pi / A) * t < (Real.pi / A) * (A / 4) :=
                mul_lt_mul_of_pos_left ht.2 (div_pos Real.pi_pos hA)
              _ = Real.pi / 4 := by field_simp
              _ < Real.pi / 2 := by linarith [Real.pi_pos]
        exact ⟨by
          apply Function.mem_support.mpr
          exact pow_ne_zero _ (Real.cos_pos_of_mem_Ioo hκ).ne',
          ⟨ht.1, ht.2.trans (by linarith [hA])⟩⟩
      exact ((Measure.measure_Ioo_pos volume).mpr (by linarith [hA])).trans_le
        (measure_mono hsub)
    · exact hcont.isOpen_support.measurableSet.nullMeasurableSet
  · intro v Dv hv
    have hi := hceq (v ∘ point) (coordinate ∘ Dv ∘ point)
      (weak_pair_of_original hv)
    dsimp only [oneWeight]
    rw [continuousWeight_integral_ambient hA (fun _ => 1) (by fun_prop)
      (fun _ _ => by norm_num),
      continuousWeight_integral_ambient hA (fun _ => 1) (by fun_prop)
        (fun _ _ => by norm_num)]
    dsimp only [κ]
    simpa [c, cosineFlux, smul_eq_mul, Function.comp_apply, coordinate_point,
      inner_eq, mul_assoc, mul_left_comm, mul_comm] using hi

theorem firstValueOne_le_cosine {A : ℝ} (hA : 0 < A) :
    firstValueOne hA ≤ (Real.pi / A) ^ 2 := by
  exact convexSpectrum_first_le (oneWeight hA) (by decide) (domain_open A)
    (domain_bounded A) (domain_convex A) (domain_nonempty hA)
    (sq_pos_of_pos (div_pos Real.pi_pos hA)) (cosine_weak_eigenfunction hA)

def cosineFluxOfSq (A μ C κ : ℝ) (hκ : κ ^ 2 = μ) :
    ClassicalFlux A μ (fun _ => 1)
      (fun t => C • Real.cos (κ * t))
      (fun t => (-C * κ) • Real.sin (κ * t)) := by
  rw [← hκ]
  exact cosineFlux A C κ

@[simp] theorem cosineFluxOfSq_value (A μ C κ : ℝ) (hκ : κ ^ 2 = μ) (t : ℝ) :
    (cosineFluxOfSq A μ C κ hκ).value t = C * Real.cos (κ * t) := by
  subst μ
  simp [cosineFluxOfSq, cosineFlux, smul_eq_mul]

@[simp] theorem cosineFluxOfSq_flux (A μ C κ : ℝ) (hκ : κ ^ 2 = μ) (t : ℝ) :
    (cosineFluxOfSq A μ C κ hκ).flux t = -C * κ * Real.sin (κ * t) := by
  subst μ
  simp [cosineFluxOfSq, cosineFlux, smul_eq_mul]

theorem firstValueOne_eq {A : ℝ} (hA : 0 < A) :
    firstValueOne hA = Real.pi ^ 2 / A ^ 2 := by
  let W := oneWeight hA
  let u := firstVectorOne hA
  let lam := firstValueOne hA
  have hu : Variational.IsEigenfunction (scalarMap W) lam u :=
    firstVectorOne_eigen hA
  obtain ⟨c, hc0, hcA⟩ := neumann_form_classical_regularity hA (fun _ => 1)
    (by fun_prop) (fun _ _ => by norm_num) u hu
  have hcne : ∃ t ∈ Icc (0 : ℝ) A, c.value t ≠ 0 :=
    representative_nonzero W u hu.1 c.value_ae
  let κ := Real.sqrt lam
  let C := c.value 0
  have hlam0 : 0 ≤ lam := (firstValueOne_pos hA).le
  have hκsq : κ ^ 2 = lam := Real.sq_sqrt hlam0
  let d := cosineFluxOfSq A lam C κ hκsq
  have hC : C ≠ 0 := by
    intro hC0
    obtain ⟨t, ht, hne⟩ := hcne
    exact hne (c.zero_of_zero_initial (by fun_prop) (fun _ _ => by norm_num)
      hC0 hc0 t ht).1
  have hcd : ∀ t ∈ Icc (0 : ℝ) A,
      c.value t = d.value t ∧ c.flux t = d.flux t :=
    c.eq_of_initial d (by fun_prop) (fun _ _ => by norm_num)
      (by simp [d, C]) (by simp [d, hc0])
  have hsin : Real.sin (κ * A) = 0 := by
    have hdA : d.flux A = 0 := (hcd A ⟨hA.le, le_rfl⟩).2.symm.trans hcA
    simp only [d, cosineFluxOfSq_flux] at hdA
    rcases mul_eq_zero.mp hdA with hneg | hsin
    · rcases mul_eq_zero.mp hneg with hC0 | hκ
      · exact False.elim (hC (neg_eq_zero.mp hC0))
      · exact False.elim ((Real.sqrt_pos.mpr (firstValueOne_pos hA)).ne' hκ)
    · exact hsin
  have hκpos : 0 < κ := Real.sqrt_pos.mpr (firstValueOne_pos hA)
  have hκle : κ ≤ Real.pi / A := by
    apply Real.sqrt_le_iff.mpr
    exact ⟨(div_pos Real.pi_pos hA).le, by
      simpa only [κ] using firstValueOne_le_cosine hA⟩
  have hκApos : 0 < κ * A := mul_pos hκpos hA
  have hκAle : κ * A ≤ Real.pi := by
    calc
      κ * A ≤ (Real.pi / A) * A := mul_le_mul_of_nonneg_right hκle hA.le
      _ = Real.pi := by field_simp
  have hκA : κ * A = Real.pi := by
    apply le_antisymm hκAle
    apply not_lt.mp
    intro hlt
    exact (Real.sin_pos_of_pos_of_lt_pi hκApos hlt).ne' hsin
  have hκ : κ = Real.pi / A := by
    apply (eq_div_iff hA.ne').mpr
    exact hκA
  calc
    firstValueOne hA = lam := rfl
    _ = κ ^ 2 := hκsq.symm
    _ = (Real.pi / A) ^ 2 := by rw [hκ]
    _ = Real.pi ^ 2 / A ^ 2 := by ring

/-- Every actual form eigenfunction at the first positive value has the
unique continuous cosine representative. -/
theorem first_eigenfunction_cosine_rep {A : ℝ} (hA : 0 < A)
    (u : graph (oneWeight hA))
    (hu : Variational.IsEigenfunction (scalarMap (oneWeight hA))
      (firstValueOne hA) u) :
    ∃ F : ℝ → ℝ, ∃ C : ℝ, C ≠ 0 ∧
      ContDiffOn ℝ 2 F (Icc 0 A) ∧
      F =ᵐ[volume.restrict (Ioo 0 A)] (scalarMap (oneWeight hA) u ∘ point) ∧
      (∀ t ∈ Icc 0 A, F t = C * Real.cos (Real.pi * t / A)) ∧
      ∀ G : ℝ → ℝ, ContinuousOn G (Icc 0 A) →
        G =ᵐ[volume.restrict (Ioo 0 A)] (scalarMap (oneWeight hA) u ∘ point) →
        EqOn G F (Icc 0 A) := by
  let lam := firstValueOne hA
  obtain ⟨c, hc0, _hcA⟩ := neumann_form_classical_regularity hA (fun _ => 1)
    (by fun_prop) (fun _ _ => by norm_num) u hu
  have hcne : ∃ t ∈ Icc (0 : ℝ) A, c.value t ≠ 0 :=
    representative_nonzero (oneWeight hA) u hu.1 c.value_ae
  let κ := Real.pi / A
  let C := c.value 0
  have hsq : κ ^ 2 = lam := by
    dsimp only [κ, lam]
    rw [firstValueOne_eq hA]
    ring
  let d := cosineFluxOfSq A lam C κ hsq
  have hC : C ≠ 0 := by
    intro hC0
    obtain ⟨t, ht, hne⟩ := hcne
    exact hne (c.zero_of_zero_initial (by fun_prop) (fun _ _ => by norm_num)
      hC0 hc0 t ht).1
  have hcd : ∀ t ∈ Icc (0 : ℝ) A, c.value t = d.value t ∧ c.flux t = d.flux t :=
    c.eq_of_initial d (by fun_prop) (fun _ _ => by norm_num)
      (by simp [d, C]) (by simp [d, hc0])
  refine ⟨c.value, C, hC, c.value_contDiff, c.value_ae, ?_, ?_⟩
  · intro t ht
    rw [(hcd t ht).1]
    simp only [d, cosineFluxOfSq_value, κ]
    congr 2
    field_simp
  · intro G hG hGae
    exact continuous_representative_unique hA hG c.value_contDiff.continuousOn
      (hGae.trans c.value_ae.symm)

/-- An exact characterization of a two-sided signed maximum. -/
def HasSignedMaximumValue (f : ℝ → ℝ) (S : Set ℝ) (m : ℝ) : Prop :=
  (∀ x ∈ S, f x ≤ m ∧ -f x ≤ m) ∧
    (∃ x ∈ S, f x = m) ∧ (∃ x ∈ S, -f x = m)

theorem hasSignedMaximumValue_congr {f g : ℝ → ℝ} {S : Set ℝ} {m : ℝ}
    (hf : HasSignedMaximumValue f S m) (hfg : Set.EqOn f g S) :
    HasSignedMaximumValue g S m := by
  rcases hf with ⟨hbound, ⟨xp, hxpS, hxp⟩, ⟨xn, hxnS, hxn⟩⟩
  refine ⟨fun x hx => ?_, ⟨xp, hxpS, ?_⟩, ⟨xn, hxnS, ?_⟩⟩
  · simpa only [← hfg hx] using hbound x hx
  · simpa only [← hfg hxpS] using hxp
  · simpa only [← hfg hxnS] using hxn

theorem cosine_signed_extrema {A C : ℝ} (hA : 0 < A) (hC : C ≠ 0) :
    let F := fun t : ℝ => C * Real.cos (Real.pi * t / A)
    HasSignedMaximumValue F (Icc 0 A) |C| ∧
      HasSignedMaximumValue F ({0, A} : Set ℝ) |C| ∧
      0 < |C| ∧ |C| / |C| = 1 := by
  dsimp only
  have hbound (t : ℝ) :
      C * Real.cos (Real.pi * t / A) ≤ |C| ∧
        -(C * Real.cos (Real.pi * t / A)) ≤ |C| := by
    have habs : |C * Real.cos (Real.pi * t / A)| ≤ |C| := by
      rw [abs_mul]
      calc
        |C| * |Real.cos (Real.pi * t / A)| ≤ |C| * 1 :=
          mul_le_mul_of_nonneg_left (Real.abs_cos_le_one _) (abs_nonneg C)
        _ = |C| := mul_one _
    exact ⟨(le_abs_self _).trans habs, (neg_le_abs _).trans habs⟩
  have hzero : C * Real.cos (Real.pi * 0 / A) = C := by simp
  have hend : C * Real.cos (Real.pi * A / A) = -C := by
    rw [mul_div_cancel_right₀ Real.pi hA.ne', Real.cos_pi]
    ring
  have hwitness :
      (∃ x ∈ ({0, A} : Set ℝ), C * Real.cos (Real.pi * x / A) = |C|) ∧
      (∃ x ∈ ({0, A} : Set ℝ), -(C * Real.cos (Real.pi * x / A)) = |C|) := by
    rcases le_total 0 C with hC0 | hC0
    · refine ⟨⟨0, by simp, ?_⟩, ⟨A, by simp, ?_⟩⟩
      · rw [hzero, abs_of_nonneg hC0]
      · rw [hend, neg_neg, abs_of_nonneg hC0]
    · have hCn : C ≤ 0 := hC0
      refine ⟨⟨A, by simp, ?_⟩, ⟨0, by simp, ?_⟩⟩
      · rw [hend, abs_of_nonpos hCn]
      · rw [hzero, abs_of_nonpos hCn]
  have hfront : HasSignedMaximumValue
      (fun t : ℝ => C * Real.cos (Real.pi * t / A)) ({0, A} : Set ℝ) |C| :=
    ⟨fun x _ => hbound x, hwitness⟩
  have hclosure : HasSignedMaximumValue
      (fun t : ℝ => C * Real.cos (Real.pi * t / A)) (Icc 0 A) |C| := by
    refine ⟨fun x _ => hbound x, ?_, ?_⟩
    · obtain ⟨x, hx, he⟩ := hwitness.1
      exact ⟨x, by rcases hx with (rfl | rfl) <;> simp [hA.le], he⟩
    · obtain ⟨x, hx, he⟩ := hwitness.2
      exact ⟨x, by rcases hx with (rfl | rfl) <;> simp [hA.le], he⟩
  exact ⟨hclosure, hfront, abs_pos.mpr hC, div_self (abs_ne_zero.mpr hC)⟩

theorem first_eigenfunction_signed_extrema {A : ℝ} (hA : 0 < A)
    (u : graph (oneWeight hA))
    (hu : Variational.IsEigenfunction (scalarMap (oneWeight hA))
      (firstValueOne hA) u) :
    ∃ F C, C ≠ 0 ∧
      F =ᵐ[volume.restrict (Ioo 0 A)] (scalarMap (oneWeight hA) u ∘ point) ∧
      HasSignedMaximumValue F (Icc 0 A) |C| ∧
      HasSignedMaximumValue F ({0, A} : Set ℝ) |C| ∧
      0 < |C| ∧ |C| / |C| = 1 := by
  obtain ⟨F, C, hC, _hF, hFae, hformula, _hunique⟩ :=
    first_eigenfunction_cosine_rep hA u hu
  have hext := cosine_signed_extrema hA hC
  refine ⟨F, C, hC, hFae, ?_, ?_, hext.2.2.1, hext.2.2.2⟩
  · exact hasSignedMaximumValue_congr hext.1 fun t ht => (hformula t ht).symm
  · apply hasSignedMaximumValue_congr hext.2.1
    intro t ht
    simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at ht
    rcases ht with ht | ht
    · simpa only [ht] using (hformula 0 ⟨le_rfl, hA.le⟩).symm
    · simpa only [ht] using (hformula A ⟨hA.le, le_rfl⟩).symm

/-- The sharp Poincaré variance constant for the uniform probability measure
on the interval.  The constant is the reciprocal of the first nonzero value
identified above, hence exactly `A² / π²`. -/
theorem sharp_uniform_variance_bound {A : ℝ} (hA : 0 < A) :
    ProbabilityVariance.HasVarianceBound
      ((oneWeight hA).normalize
        (open_domain_measure_ne_zero (domain_open A) (domain_nonempty hA)))
      (A ^ 2 / Real.pi ^ 2) := by
  let hD : volume.restrict (domain A) ≠ 0 :=
    open_domain_measure_ne_zero (domain_open A) (domain_nonempty hA)
  have hρ : 0 < Real.pi ^ 2 / A ^ 2 :=
    div_pos (sq_pos_of_pos Real.pi_pos) (sq_pos_of_pos hA)
  have hb := WeightedSobolev.normalized_variance_of_first_lower_bound
    (oneWeight hA) (domain_open A) (domain_convex A).isPreconnected
    (neumannSpectrum hA (oneWeight hA)) (neumann_zero hA (oneWeight hA))
    hD hρ (by
      change Real.pi ^ 2 / A ^ 2 ≤ firstValueOne hA
      rw [firstValueOne_eq hA])
  have hc : (Real.pi ^ 2 / A ^ 2)⁻¹ = A ^ 2 / Real.pi ^ 2 := by
    field_simp [hA.ne', Real.pi_ne_zero]
  simpa only [hD, hc] using hb

/-- The same sharp bound in the original real weak-derivative coordinates. -/
theorem sharp_variance_zero_interval {A : ℝ} (hA : 0 < A)
    {f g : ℝ → ℝ} (hfg : HasWeakDerivative (Ioo 0 A) f g) :
    let fI := A⁻¹ * ∫ t in Ioo 0 A, f t
    (∫ t in Ioo 0 A, |f t - fI| ^ 2) ≤
      (A ^ 2 / Real.pi ^ 2) * ∫ t in Ioo 0 A, |g t| ^ 2 := by
  dsimp only
  let fI := A⁻¹ * ∫ t in Ioo 0 A, f t
  let F : Space 1 → ℝ := fun x => f (coordinate x) - fI
  let G : Space 1 → Space 1 := fun x => point (g (coordinate x))
  have hFG : HasH1Gradient (domain A) F G := by
    have hsub := (weakDerivative_iff_gradient.mp hfg).sub
      (hasH1Gradient_const (domain A) fI)
    have he :
        (point ∘ g ∘ coordinate) - (fun _ => 0) = G := by
      funext x
      simp only [Pi.sub_apply, sub_zero, G, Function.comp_apply]
    rw [he] at hsub
    exact hsub
  have hfInt : Integrable f (volume.restrict (Ioo 0 A)) :=
    hfg.1.integrable (by norm_num)
  have hmean : ∫ x, F x ∂(oneWeight hA).measure = 0 := by
    have hconvert : (∫ x, F x ∂(oneWeight hA).measure) =
        ∫ t in Ioo 0 A, (1 : ℝ) * F (point t) :=
      continuousWeight_integral_ambient hA (fun _ => 1) (by fun_prop)
        (by intros; norm_num) F
    rw [hconvert]
    simp only [one_mul, F, coordinate_point]
    rw [integral_sub hfInt (integrable_const fI), integral_const]
    simp only [Measure.real, Measure.restrict_apply_univ, measurableSet_Ioo,
      Real.volume_Ioo, sub_zero, ENNReal.toReal_ofReal hA.le, smul_eq_mul,
      fI]
    field_simp
    ring
  have hb := WeightedSobolev.first_raw_energy_of_integral_zero
    (oneWeight hA) (domain_open A) (domain_convex A).isPreconnected
    (neumannSpectrum hA (oneWeight hA)) (neumann_zero hA (oneWeight hA))
    hFG hmean
  change firstValueOne hA * (∫ x, F x ^ 2 ∂(oneWeight hA).measure) ≤
    ∫ x, ‖G x‖ ^ 2 ∂(oneWeight hA).measure at hb
  have hconvertF : (∫ x, F x ^ 2 ∂(oneWeight hA).measure) =
      ∫ t in Ioo 0 A, (1 : ℝ) * F (point t) ^ 2 :=
    continuousWeight_integral_ambient hA (fun _ => 1) (by fun_prop)
      (by intros; norm_num) (fun x => F x ^ 2)
  have hconvertG : (∫ x, ‖G x‖ ^ 2 ∂(oneWeight hA).measure) =
      ∫ t in Ioo 0 A, (1 : ℝ) * ‖G (point t)‖ ^ 2 :=
    continuousWeight_integral_ambient hA (fun _ => 1) (by fun_prop)
      (by intros; norm_num) (fun x => ‖G x‖ ^ 2)
  rw [firstValueOne_eq hA, hconvertF, hconvertG] at hb
  simp only [one_mul, F, G, coordinate_point, RealLine.norm_point,
    Real.norm_eq_abs] at hb
  have hρ : 0 < Real.pi ^ 2 / A ^ 2 :=
    div_pos (sq_pos_of_pos Real.pi_pos) (sq_pos_of_pos hA)
  have hdiv :
      (∫ t in Ioo 0 A, (f t - fI) ^ 2) ≤
        (∫ t in Ioo 0 A, |g t| ^ 2) / (Real.pi ^ 2 / A ^ 2) := by
    apply (le_div_iff₀ hρ).2
    nlinarith [hb]
  have hc :
      (∫ t in Ioo 0 A, (f t - fI) ^ 2) ≤
        (A ^ 2 / Real.pi ^ 2) * ∫ t in Ioo 0 A, |g t| ^ 2 := by
    convert hdiv using 1 <;> field_simp [hA.ne', Real.pi_ne_zero]
  simpa only [sq_abs] using hc

theorem translate_weak_pair_to_zero {a b : ℝ} (hab : a < b) {f g : ℝ → ℝ}
    (hfg : HasWeakDerivative (Ioo a b) f g) :
    HasWeakDerivative (Ioo 0 (b - a)) (fun s => f (s + a)) (fun s => g (s + a)) :=
  hfg.translate_interval

theorem translated_cosine_formula {a b C x : ℝ} (hab : a < b) :
    C * Real.cos (Real.pi * (x - a) / (b - a)) =
      (fun s => C * Real.cos (Real.pi * s / (b - a))) (x - a) := rfl

end HotSpots.Interval
