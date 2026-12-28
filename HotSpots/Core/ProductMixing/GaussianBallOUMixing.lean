import HotSpots.Heat.Gradient.ActualNeumannGradient
import HotSpots.Core.ProductMixing.TwoPointDomainTransfer
import HotSpots.Core.ProductMixing.GaussianBallGeometry
import HotSpots.Heat.Semigroup.NeumannHeatMass
import HotSpots.Core.ProductMixing.ProbabilityLipschitzOscillation

/-! Analytic Ornstein--Uhlenbeck mixing for the actual variational
Neumann heat on the Gaussian ball. No reflected process is used. -/

noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 1200000
open MeasureTheory Set Metric Filter
open scoped Topology ContDiff NNReal ENNReal

namespace HotSpots.GaussianBall

theorem actual_transverse_ou_mixing
    (k : ℕ) (t : ℝ≥0) (ht : 1 ≤ t)
    (f : WeightedSobolev.ScalarL2 (ouWeight (n := k + 1) (by omega)))
    (hf : MemLp f (⊤ : ENNReal) (ouWeight (n := k + 1) (by omega)).measure) :
    letI : CompactSpace (closure (ouDomain (k + 1))) :=
      isCompact_iff_compactSpace.mp (ouDomain_bounded (k + 1)).isCompact_closure
    letI : IsFiniteMeasure (volume.restrict (ouDomain (k + 1))) :=
      ⟨by simpa using (ouDomain_bounded (k + 1)).measure_lt_top (μ := volume)⟩
    ∃ F : C(closure (ouDomain (k + 1)), ℝ),
      WeightedSobolev.closureInput (ouWeight (n := k + 1) (by omega))
          (ouDomain_open (k + 1)) (ouDomain_bounded (k + 1)) F =
        WeightedSobolev.neumannHeat (ouWeight (n := k + 1) (by omega)) (by omega)
          (ouDomain_open (k + 1)) (ouDomain_bounded (k + 1))
          (ouDomain_convex (k + 1)) (ouDomain_nonempty (by omega)) t f ∧
      ∀ y : closure (ouDomain (k + 1)),
        ‖F y - ∫ x, f x ∂(ouWeight (n := k + 1) (by omega)).measure‖ ≤
          2 * Real.sqrt 2 * Real.exp 2 * Real.sqrt (k + 1 : ℝ) *
            Real.exp (-2 * (t : ℝ)) *
              (eLpNorm f (⊤ : ENNReal)
                (ouWeight (n := k + 1) (by omega)).measure).toReal := by
  let n : ℕ := k + 1
  have hn : 0 < n := by simp [n]
  let R : ℝ := radius n
  have hR : 0 < R := by simpa [R] using radius_pos hn
  let D : Set (Space n) := ouDomain n
  let W : WeightedSobolev.Weight D := ouWeight hn
  have ho : IsOpen D := ouDomain_open n
  have hb : Bornology.IsBounded D := ouDomain_bounded n
  have hc : Convex ℝ D := ouDomain_convex n
  have hne : D.Nonempty := ouDomain_nonempty hn
  let U : Space n → ℝ := potential n R
  have hU : ContDiff ℝ ∞ U := potential_smooth n R
  have hUc : ConvexOn ℝ D U := potential_convex n R D hc
  letI : CompactSpace (closure D) :=
    isCompact_iff_compactSpace.mp hb.isCompact_closure
  letI : IsFiniteMeasure (volume.restrict D) :=
    ⟨by simpa using hb.measure_lt_top (μ := volume)⟩
  letI : IsProbabilityMeasure W.measure := by
    dsimp only [W, D, ouWeight, ouDomain]
    infer_instance
  obtain ⟨LU, hLUcl⟩ : ∃ LU : ℝ≥0, LipschitzOnWith LU U (closure D) :=
    hU.contDiffOn.exists_lipschitzOnWith (by simp) hc.closure hb.isCompact_closure
  have hLU : LipschitzOnWith LU U D := hLUcl.mono subset_closure
  have hdensity : ∀ᵐ x ∂volume.restrict D,
      (W.density x : ℝ) = Real.exp (-U x) := by
    apply Eventually.of_forall
    intro x
    exact potential_density n hn hR x
  let M : ℝ := (eLpNorm f (⊤ : ENNReal) W.measure).toReal
  have hM : 0 ≤ M := ENNReal.toReal_nonneg
  have hsmooth := WeightedSobolev.actual_neumann_heat_gradient W hn ho hb hc hne
    hLU hUc hdensity (1 : ℝ≥0) (by norm_num) f hf
  obtain ⟨G, hGLip, hGbound, hGrep⟩ := hsmooth.1
  let g : C(closure D, ℝ) :=
    WeightedSobolev.closureOfRepresentative G hGLip.continuousOn
  have hgInput : WeightedSobolev.closureInput W ho hb g =
      WeightedSobolev.neumannHeat W hn ho hb hc hne 1 f :=
    WeightedSobolev.closureOfRepresentative_input W ho hb hGLip.continuousOn _ hGrep
  let Lone : ℝ≥0 :=
    ⟨M / Real.sqrt (2 * ((1 : ℝ≥0) : ℝ)),
      div_nonneg hM (Real.sqrt_nonneg _)⟩
  have hgLip : LipschitzWith Lone g := by
    apply LipschitzWith.of_dist_le_mul
    intro x y
    have hh := hGLip.dist_le_mul x.1 x.2 y.1 y.2
    change dist (G x.1) (G y.1) ≤ (Lone : ℝ) * dist x.1 y.1
    exact hh
  let s : ℝ≥0 := t - 1
  let q : Space n → ℝ := ClassicalPDE.radiusSquare 0
  have hDq : {x : Space n | q x < R ^ 2} = D := by
    simpa only [q, D, ouDomain, R] using quadratic_sublevel_eq_ball hR
  have hq : ContDiff ℝ ∞ q := ClassicalPDE.radiusSquare_smooth 0
  have hqc : ConvexOn ℝ univ q := quadratic_convex n
  have hgq : ∀ x, q x = R ^ 2 → gradient q x ≠ 0 := by
    intro x hx
    exact quadratic_boundary_gradient_ne_zero hR hx
  have hmono : ∀ x y, q x < R ^ 2 → q y < R ^ 2 →
      2 * ‖x - y‖ ^ 2 ≤ inner ℝ (gradient U x - gradient U y) (x - y) := by
    intro x y _ _
    exact (potential_monotone n R x y).le
  have hmonoD : ∀ x y, x ∈ D → y ∈ D →
      2 * ‖x - y‖ ^ 2 ≤ inner ℝ (gradient U x - gradient U y) (x - y) := by
    intro x y hx hy
    apply hmono x y
    · change x ∈ {z : Space n | q z < R ^ 2}
      rw [hDq]
      exact hx
    · change y ∈ {z : Space n | q z < R ^ 2}
      rw [hDq]
      exact hy
  obtain ⟨F, hFsInput, hFLip⟩ :=
    WeightedSobolev.actual_neumann_twoPoint_contraction_of_domain_eq
      (n := k) (D := D) (q := q) (U := U) (c := R ^ 2) (ρ := 2)
      hDq.symm hq hqc ho hb hc hne hgq isOpen_univ (by simp) hU.contDiffOn
      W hdensity (by norm_num) hmonoD g hgLip s
  have hFInput : WeightedSobolev.closureInput W ho hb F =
      WeightedSobolev.neumannHeat W hn ho hb hc hne t f := by
    have htrans : s + 1 = t := tsub_add_cancel_of_le ht
    rw [hgInput, ← WeightedSobolev.neumannHeat_semigroup, htrans] at hFsInput
    exact hFsInput
  refine ⟨F, ?_, ?_⟩
  · simpa only [n, D, W, hn, ho, hb, hc, hne] using hFInput
  · intro y
    have hFLipExt : LipschitzOnWith
        ⟨ClassicalPDE.decayingSlope 2 (Lone : ℝ) s,
          ClassicalPDE.decayingSlope_nonneg Lone.coe_nonneg⟩
        (WeightedSobolev.closureExtend F) (closure D) := by
      apply LipschitzOnWith.of_dist_le_mul
      intro x hx y hy
      rw [WeightedSobolev.closureExtend_apply _ hx,
        WeightedSobolev.closureExtend_apply _ hy]
      have hh := hFLip.dist_le_mul (⟨x, hx⟩ : closure D) ⟨y, hy⟩
      change dist (F ⟨x, hx⟩) (F ⟨y, hy⟩) ≤ _ * dist x y at hh
      exact hh
    have hrep := WeightedSobolev.closureInput_ae W ho hb F
    rw [hFInput] at hrep
    have hFint : Integrable (WeightedSobolev.closureExtend F) W.measure := by
      exact ((Lp.memLp (WeightedSobolev.neumannHeat W hn ho hb hc hne t f)).integrable
        (by norm_num)).congr hrep
    have hsupport : ∀ᵐ x ∂W.measure, x ∈ closure D := by
      apply W.ae_iff.mpr
      exact (ae_restrict_mem ho.measurableSet).mono fun _ hx => subset_closure hx
    have hdiam : ∀ x ∈ closure D, ∀ z ∈ closure D,
        dist x z ≤ 4 * Real.sqrt (n : ℝ) := by
      intro x hx z hz
      have hxR : ‖x‖ ≤ R := by
        have hx' : x ∈ closedBall (0 : Space n) R := by
          rw [← closure_ball (0 : Space n) hR.ne']
          simpa only [D, ouDomain, R] using hx
        simpa only [mem_closedBall, dist_zero_right] using hx'
      have hzR : ‖z‖ ≤ R := by
        have hz' : z ∈ closedBall (0 : Space n) R := by
          rw [← closure_ball (0 : Space n) hR.ne']
          simpa only [D, ouDomain, R] using hz
        simpa only [mem_closedBall, dist_zero_right] using hz'
      calc
        dist x z = ‖x - z‖ := dist_eq_norm x z
        _ ≤ ‖x‖ + ‖z‖ := norm_sub_le x z
        _ ≤ R + R := add_le_add hxR hzR
        _ = 4 * Real.sqrt (n : ℝ) := by simp [R, radius]; ring
    have hosc := norm_sub_integral_le_of_lipschitzOn hFint hsupport hFLipExt hdiam y.2
    have hmean : (∫ x, WeightedSobolev.closureExtend F x ∂W.measure) =
        ∫ x, f x ∂W.measure := by
      rw [← WeightedSobolev.neumannHeat_integral W hn ho hb hc hne t f]
      exact integral_congr_ae hrep.symm
    rw [hmean] at hosc
    have hscoe : (s : ℝ) = (t : ℝ) - 1 := by
      exact NNReal.coe_sub ht
    have hsqrt : (Real.sqrt 2) ^ 2 = 2 := by norm_num
    have hsqrt0 : Real.sqrt 2 ≠ 0 := ne_of_gt (Real.sqrt_pos.2 (by norm_num))
    have hdiv : (4 : ℝ) / Real.sqrt 2 = 2 * Real.sqrt 2 := by
      field_simp [hsqrt0]
      nlinarith [hsqrt]
    have hconstant :
        ClassicalPDE.decayingSlope 2 (Lone : ℝ) s *
            (4 * Real.sqrt (n : ℝ)) =
          2 * Real.sqrt 2 * Real.exp 2 * Real.sqrt (n : ℝ) *
            Real.exp (-2 * (t : ℝ)) * M := by
      unfold ClassicalPDE.decayingSlope Lone
      simp only [NNReal.coe_mk, NNReal.coe_one, mul_one]
      change (M / Real.sqrt 2) * Real.exp (-2 * (s : ℝ)) *
          (4 * Real.sqrt (n : ℝ)) = _
      rw [hscoe]
      rw [show -2 * ((t : ℝ) - 1) = 2 + (-2 * (t : ℝ)) by ring,
        Real.exp_add]
      calc
        (M / Real.sqrt 2) * (Real.exp 2 * Real.exp (-2 * (t : ℝ))) *
              (4 * Real.sqrt (n : ℝ)) =
            M * Real.exp 2 * Real.exp (-2 * (t : ℝ)) *
              Real.sqrt (n : ℝ) * (4 / Real.sqrt 2) := by ring
        _ = M * Real.exp 2 * Real.exp (-2 * (t : ℝ)) *
              Real.sqrt (n : ℝ) * (2 * Real.sqrt 2) := by rw [hdiv]
        _ = _ := by ring
    change ‖WeightedSobolev.closureExtend F y.1 - ∫ x, f x ∂W.measure‖ ≤
      ClassicalPDE.decayingSlope 2 (Lone : ℝ) s * (4 * Real.sqrt (n : ℝ)) at hosc
    rw [hconstant] at hosc
    rw [WeightedSobolev.closureExtend_apply F y.2] at hosc
    simpa only [n, D, W, hn, M, Nat.cast_add, Nat.cast_one] using hosc

end HotSpots.GaussianBall
