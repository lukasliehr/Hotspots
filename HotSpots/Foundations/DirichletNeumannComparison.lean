import HotSpots.Foundations.DirichletSpectrum
import HotSpots.Foundations.FormMeanZeroAttainment
import HotSpots.Foundations.ShiftedGraphForm
import HotSpots.Foundations.PlaneWaveGraphIndependence
import HotSpots.Foundations.PlaneWaveFrequencies

/-! The strict first Neumann–Dirichlet comparison on bounded open convex
domains, using actual plane waves and finite-dimensional eigenspaces. -/
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 800000
open MeasureTheory Set

namespace HotSpots.Dirichlet
open WeightedSobolev PlaneWave
variable {d : ℕ} {D : Set (Space d)}
variable (hd : 2 ≤ d) (ho : IsOpen D) (hb : Bornology.IsBounded D)
  (hc : Convex ℝ D) (hn : D.Nonempty)

theorem first_neumann_lt_dirichlet :
    Variational.formValue (scalarMap (OrdinaryNeumann.weight D))
      (convexSpectrum (OrdinaryNeumann.weight D) (by omega) ho hb hc hn) 1 <
    value (OrdinaryNeumann.weight D) (by omega) ho hb hc hn 0 := by
  let W := OrdinaryNeumann.weight D
  have hp : 0 < d := by omega
  let s := convexSpectrum W hp ho hb hc hn
  let μ := value W hp ho hb hc hn 0
  let ν := Variational.formValue (scalarMap W) s 1
  change ν < μ
  by_contra hnot
  have hμν : μ ≤ ν := le_of_not_gt hnot
  letI : IsFiniteMeasure (volume.restrict D) := ⟨by simpa using hb.measure_lt_top (μ := volume)⟩
  have hs0 : Variational.formValue (scalarMap W) s 0 = 0 := convexSpectrum_zero W hp ho hb hc hn
  have hμ : 0 < μ := ordinary_ground_positive hp ho hb hc hn
  obtain ⟨w, hw, _hwpos, hwmean⟩ := exists_nonnegative_ground_positive_mean W hp ho hb hc hn
  let Q := shiftedForm W μ
  have hww : Q w.val w.val = 0 := by
    have hh := hw.2 w
    rw [inclusion_energy] at hh
    change energy W w.val w.val = μ * inner ℝ (scalarMap W w.val) (scalarMap W w.val) at hh
    change energy W w.val w.val - μ * inner ℝ (scalarMap W w.val) (scalarMap W w.val) = 0
    exact sub_eq_zero.mpr hh
  have hQpos (v : graph W) (hm : (∫ x, scalarMap W v x ∂W.measure) = 0) : 0 ≤ Q v v := by
    change 0 ≤ shiftedForm W μ v v
    rw [shiftedForm_self]
    have hh := first_energy_of_integral_zero W ho hc.isPreconnected s hs0 v hm
    have hle := mul_le_mul_of_nonneg_right hμν (sq_nonneg ‖scalarMap W v‖)
    dsimp [ν] at hle
    linarith
  let E := Variational.formEigenspace (scalarMap W) μ
  have hQzero (v : graph W) (hm : (∫ x, scalarMap W v x ∂W.measure) = 0)
      (he : Q v v = 0) : v ∈ E := by
    apply first_subcritical_attainment W ho hc.isPreconnected s hs0 μ hμν hm
    exact sub_eq_zero.mp (by simpa only [Q, shiftedForm_self] using he)
  let S : Submodule ℝ (graph W) := Submodule.span ℝ {w.val} ⊔ E
  letI : FiniteDimensional ℝ E :=
    Variational.formEigenspace_finiteDimensional (scalarMap W) (scalarMap_isCompactOperator W ho hb hc) μ
  letI : FiniteDimensional ℝ S := inferInstance
  have hmem (ξ : Space d) (hξ : ‖ξ‖ ^ 2 = μ) :
      cosinePair ho hb ξ ∈ S ∧ sinePair ho hb ξ ∈ S := by
    let c := cosinePair ho hb ξ
    let t := sinePair ho hb ξ
    let zc := meanCorrect W w.val c
    let zt := meanCorrect W w.val t
    have hcm : (∫ x, scalarMap W zc x ∂W.measure) = 0 :=
      meanCorrect_integral_zero W hwmean.ne' c
    have htm : (∫ x, scalarMap W zt x ∂W.measure) = 0 :=
      meanCorrect_integral_zero W hwmean.ne' t
    have hwc : Q w.val c = 0 := by
      have hh := cosine_green ho hb hc hn ξ w.2
      rw [hξ] at hh
      exact sub_eq_zero.mpr hh
    have hwt : Q w.val t = 0 := by
      have hh := sine_green ho hb hc hn ξ w.2
      rw [hξ] at hh
      exact sub_eq_zero.mpr hh
    have hQc : Q zc zc = Q c c := shiftedForm_sub_smul_self W μ _ w.val c hww hwc
    have hQt : Q zt zt = Q t t := shiftedForm_sub_smul_self W μ _ w.val t hww hwt
    have hsum : Q zc zc + Q zt zt = 0 := by
      rw [hQc, hQt]
      have hh := pair_quadratic_sum ho hb ξ
      rw [hξ] at hh
      simpa only [Q, shiftedForm_self] using hh
    have hzc : Q zc zc = 0 := by linarith [hQpos zc hcm, hQpos zt htm]
    have hzt : Q zt zt = 0 := by linarith [hQpos zc hcm, hQpos zt htm]
    have hzcE := hQzero zc hcm hzc
    have hztE := hQzero zt htm hzt
    have hwS : w.val ∈ S :=
      (le_sup_left : Submodule.span ℝ {w.val} ≤ S) (Submodule.subset_span (by simp))
    have hzcS : zc ∈ S := (le_sup_right : E ≤ S) hzcE
    have hztS : zt ∈ S := (le_sup_right : E ≤ S) hztE
    constructor
    · have hh := S.add_mem hzcS (S.smul_mem ((∫ x, scalarMap W c x ∂W.measure) /
        (∫ x, scalarMap W w.val x ∂W.measure)) hwS)
      simpa only [zc, meanCorrect, sub_add_cancel] using hh
    · have hh := S.add_mem hztS (S.smul_mem ((∫ x, scalarMap W t x ∂W.measure) /
        (∫ x, scalarMap W w.val x ∂W.measure)) hwS)
      simpa only [zt, meanCorrect, sub_add_cancel] using hh
  obtain ⟨ξ, hi, hnorm⟩ := exists_injective_frequencies hd (Real.sqrt μ) (Real.sqrt_pos.mpr hμ)
  apply not_all_mem_finite_subspace ho hb ξ hi hn S
  intro j
  apply hmem
  rw [hnorm, Real.sq_sqrt hμ.le]

theorem first_neumann_dirichlet_bounds :
    0 < Variational.formValue (scalarMap (OrdinaryNeumann.weight D))
      (convexSpectrum (OrdinaryNeumann.weight D) (by omega) ho hb hc hn) 1 ∧
    Variational.formValue (scalarMap (OrdinaryNeumann.weight D))
      (convexSpectrum (OrdinaryNeumann.weight D) (by omega) ho hb hc hn) 1 <
    value (OrdinaryNeumann.weight D) (by omega) ho hb hc hn 0 :=
  ⟨convexSpectrum_first_positive _ (by omega) ho hb hc hn,
    first_neumann_lt_dirichlet hd ho hb hc hn⟩

end HotSpots.Dirichlet
