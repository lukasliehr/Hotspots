import HotSpots.Barrel.OuterTrace.BoundedWeakMultiplier
import HotSpots.Regularity.SmoothHeat.ClassicalDivergence
import HotSpots.Barrel.Angular.L2InnerMultiplier
import HotSpots.Sobolev.Approximation.UniformL2Limit
import HotSpots.Regularity.Elliptic.VectorDifferencePairing
import HotSpots.Heat.Approximation.HilbertWeakSubsequence
import HotSpots.Heat.Approximation.L2CoordinateBasis
import HotSpots.Spectrum.Forms.ConvexNeumannSpectrum
import HotSpots.Sobolev.Calculus.LocalC1Multiplier

/-!
# The transport equation from stiff weighted eigenfunctions

Compact smooth vector fields test weak gradients.  Consequently uniform
convergence of the scalar representatives is enough to pass every such
gradient pairing to the limit; no pointwise restriction of an almost
everywhere gradient, and no assumed weak-gradient convergence, is used.
-/

noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 800000
open MeasureTheory Set Filter Metric
open scoped Topology ContDiff NNReal

namespace HotSpots.WeakTransport

variable {d : ℕ} {D : Set (Space d)}

/-- Integration by parts against a compactly supported smooth vector field,
using only the actual distributional gradient pair. -/
theorem weak_gradient_pairing_eq_neg_divergence
    (ho : IsOpen D) (hb : Bornology.IsBounded D)
    {f : Space d → ℝ} {G V : Space d → Space d}
    (hf : HasH1Gradient D f G)
    (hV : ContDiff ℝ ∞ V) (hVc : HasCompactSupport V)
    (hVs : tsupport V ⊆ D) :
    (∫ x in D, inner ℝ (G x) (V x)) =
      -(∫ x in D, f x * coordinateDivergence V x) := by
  let e : Fin d → Space d := fun i => EuclideanSpace.single i 1
  let phi : Fin d → Sobolev.Test D := fun i =>
    { toFun := fun x => V x i
      smooth := (PiLp.proj (𝕜 := ℝ) 2 (fun _ : Fin d => ℝ) i).contDiff.comp hV
      compact := by
        change HasCompactSupport ((fun w : Space d => w i) ∘ V)
        exact hVc.comp_left rfl
      supported := (tsupport_comp_subset (g := fun w : Space d => w i) (by simp) V).trans hVs }
  have hcoord (i : Fin d) :
      (∫ x in D, f x * fderiv ℝ (phi i) x (e i)) =
        -(∫ x in D, inner ℝ (G x) (e i) * phi i x) :=
    (hf.weakPartial (e i)).2.2 (phi i)
  have hsum :
      (∑ i : Fin d, ∫ x in D, f x * fderiv ℝ (phi i) x (e i)) =
        ∑ i : Fin d, -(∫ x in D, inner ℝ (G x) (e i) * phi i x) := by
    exact Finset.sum_congr rfl (fun i _ => hcoord i)
  have hleft :
      (∑ i : Fin d, ∫ x in D, f x * fderiv ℝ (phi i) x (e i)) =
        ∫ x in D, f x * coordinateDivergence V x := by
    rw [← integral_finsetSum Finset.univ]
    · apply integral_congr_ae
      exact Eventually.of_forall fun x => by
        simp only [coordinateDivergence, phi, e]
        rw [Finset.mul_sum]
    · intro i _
      exact hf.1.integrable_mul
        (test_fderiv_memLp (phi i).smooth (phi i).compact (e i))
  have hright :
      (∑ i : Fin d, ∫ x in D, inner ℝ (G x) (e i) * phi i x) =
        ∫ x in D, inner ℝ (G x) (V x) := by
    rw [← integral_finsetSum Finset.univ]
    · apply integral_congr_ae
      exact Eventually.of_forall fun x => by
        simpa only [phi, e, EuclideanSpace.inner_single_left, map_one, one_mul,
          real_inner_comm (G x)] using
          (L2Raw.inner_eq_sum_coordinates (G x) (V x)).symm
    · intro i _
      exact (hf.2.1.inner_const (e i)).integrable_mul
        (test_memLp (phi i).smooth (phi i).compact)
  simp only [Finset.sum_neg_distrib] at hsum
  rw [hleft, hright] at hsum
  linarith only [hsum]

/-- The exponential H1 test cancels the stiff weight exactly. -/
theorem exponential_test_cancellation
    {Psi eta u : Space d → ℝ} {G : Space d → Space d}
    {ell lambda : ℝ}
    (hPsi : ContDiff ℝ ∞ Psi) (heta : ContDiff ℝ ∞ eta)
    (hetac : HasCompactSupport eta) (hetas : tsupport eta ⊆ D)
    (hu : HasH1Gradient D u G)
    (heigen : ∀ (v : Space d → ℝ) (H : Space d → Space d),
      HasH1Gradient D v H →
      (∫ x in D, Real.exp (-ell * Psi x) * inner ℝ (G x) (H x)) =
        lambda * ∫ x in D, Real.exp (-ell * Psi x) * u x * v x) :
    (∫ x in D, inner ℝ (G x) (gradient eta x)) +
        ell * ∫ x in D, eta x * inner ℝ (G x) (gradient Psi x) =
      lambda * ∫ x in D, u x * eta x := by
  let v : Space d → ℝ := fun x => Real.exp (ell * Psi x) * eta x
  let H : Space d → Space d := fun x =>
    Real.exp (ell * Psi x) • gradient eta x +
      (ell * Real.exp (ell * Psi x) * eta x) • gradient Psi x
  have hvSmooth : ContDiff ℝ ∞ v := by
    dsimp only [v]
    fun_prop
  have hvCompact : HasCompactSupport v := by
    exact hetac.mul_left
  have hgrad : gradient v = H := by
    funext x
    apply ext_inner_right ℝ
    intro w
    rw [inner_gradient_left]
    have hdPsi := (hPsi.differentiable (by simp) x).hasFDerivAt
    have hdeta := (heta.differentiable (by simp) x).hasFDerivAt
    have hd := ((hdPsi.const_mul ell).exp.mul hdeta)
    change (fderiv ℝ ((fun x => Real.exp (ell * Psi x)) * eta) x) w = _
    rw [hd.fderiv]
    dsimp only [v, H]
    simp only [ContinuousLinearMap.add_apply, ContinuousLinearMap.smul_apply,
      smul_eq_mul, inner_add_left, real_inner_smul_left, inner_gradient_left]
    ring
  have hv : HasH1Gradient D v H := by
    rw [← hgrad]
    exact hasH1Gradient_test hvSmooth hvCompact
  have h := heigen v H hv
  have hleft :
      (∫ x in D, Real.exp (-ell * Psi x) * inner ℝ (G x) (H x)) =
        (∫ x in D, inner ℝ (G x) (gradient eta x)) +
          ell * ∫ x in D, eta x * inner ℝ (G x) (gradient Psi x) := by
    have hpoint : (fun x => Real.exp (-ell * Psi x) * inner ℝ (G x) (H x)) =
        fun x => inner ℝ (G x) (gradient eta x) +
          ell * (eta x * inner ℝ (G x) (gradient Psi x)) := by
      funext x
      dsimp only [H]
      rw [inner_add_right, real_inner_smul_right, real_inner_smul_right]
      have hp := Real.exp_pos (ell * Psi x)
      rw [show -ell * Psi x = -(ell * Psi x) by ring, Real.exp_neg]
      field_simp [hp.ne']
      <;> ring
    rw [hpoint, integral_add]
    · rw [← integral_const_mul]
    · exact L2Raw.integrable_inner hu.2.1
        ((continuous_gradient (heta.of_le (by simp))).memLp_of_hasCompactSupport
          (compactSupport_gradient hetac))
    · have hgradPsi : ContDiff ℝ ∞ (gradient Psi) :=
        (InnerProductSpace.toDual ℝ (Space d)).symm.contDiff.comp
          (hPsi.fderiv_right (by simp))
      have hvec : MemLp (fun x => eta x • gradient Psi x) 2
          (volume.restrict D) :=
        (heta.continuous.smul hgradPsi.continuous).memLp_of_hasCompactSupport
          hetac.smul_right
      have hi := L2Raw.integrable_inner hu.2.1 hvec
      have hi' : Integrable
          (fun x => eta x * inner ℝ (G x) (gradient Psi x))
          (volume.restrict D) := by
        apply hi.congr
        exact Eventually.of_forall fun x => by
          change inner ℝ (G x) (eta x • gradient Psi x) =
            eta x * inner ℝ (G x) (gradient Psi x)
          rw [real_inner_smul_right]
      exact hi'.const_mul ell
  have hright :
      (∫ x in D, Real.exp (-ell * Psi x) * u x * v x) =
        ∫ x in D, u x * eta x := by
    apply integral_congr_ae
    exact Eventually.of_forall fun x => by
      dsimp only [v]
      have hp := Real.exp_pos (ell * Psi x)
      rw [show -ell * Psi x = -(ell * Psi x) by ring, Real.exp_neg]
      field_simp [hp.ne']
      <;> ring
  rwa [hleft, hright] at h

/-- The same cancellation with only local `C¹` regularity of the stiff
potential.  The two explicit bounds are exactly the bounds automatic on a
compact subset of the open wing. -/
theorem exponential_test_cancellation_c1
    (ho : IsOpen D) (hb : Bornology.IsBounded D) (hc : Convex ℝ D)
    (hn : D.Nonempty)
    {Psi eta u : Space d → ℝ} {G : Space d → Space d}
    {C M ell lambda : ℝ}
    (hPsi : ContDiffOn ℝ 1 Psi D)
    (hPsib : ∀ᵐ x ∂volume.restrict D, ‖Psi x‖ ≤ C)
    (hgradPsib : ∀ᵐ x ∂volume.restrict D, ‖gradient Psi x‖ ≤ M)
    (heta : ContDiff ℝ ∞ eta) (hetac : HasCompactSupport eta)
    (hu : HasH1Gradient D u G)
    (heigen : ∀ (v : Space d → ℝ) (H : Space d → Space d),
      HasH1Gradient D v H →
      (∫ x in D, Real.exp (-ell * Psi x) * inner ℝ (G x) (H x)) =
        lambda * ∫ x in D, Real.exp (-ell * Psi x) * u x * v x) :
    (∫ x in D, inner ℝ (G x) (gradient eta x)) +
        ell * ∫ x in D, eta x * inner ℝ (G x) (gradient Psi x) =
      lambda * ∫ x in D, u x * eta x := by
  let a : Space d → ℝ := fun x => Real.exp (ell * Psi x)
  let v : Space d → ℝ := fun x => a x * eta x
  let Q : Space d → Space d := fun x =>
    a x • gradient eta x + eta x • gradient a x
  have haC1 : ContDiffOn ℝ 1 a D := by
    dsimp only [a]
    fun_prop
  have hagrad (x : Space d) (hx : x ∈ D) :
      gradient a x = (ell * Real.exp (ell * Psi x)) • gradient Psi x := by
    have hdPsi := ((hPsi.differentiableOn (by norm_num) x hx).differentiableAt
      (ho.mem_nhds hx)).hasFDerivAt
    have hd := (hdPsi.const_mul ell).exp
    apply ext_inner_right ℝ
    intro w
    rw [inner_gradient_left]
    change (fderiv ℝ (fun y => Real.exp (ell * Psi y)) x) w = _
    rw [hd.fderiv, real_inner_smul_left, inner_gradient_left]
    simp only [ContinuousLinearMap.smul_apply, smul_eq_mul]
    ring
  have hab : ∀ᵐ x ∂volume.restrict D,
      ‖a x‖ ≤ Real.exp (|ell| * C) := by
    filter_upwards [hPsib] with x hx
    dsimp only [a]
    rw [Real.norm_eq_abs, abs_of_pos (Real.exp_pos _)]
    apply Real.exp_le_exp.mpr
    calc
      ell * Psi x ≤ |ell * Psi x| := le_abs_self _
      _ = |ell| * |Psi x| := abs_mul _ _
      _ ≤ |ell| * C := mul_le_mul_of_nonneg_left (by simpa only [Real.norm_eq_abs] using hx)
        (abs_nonneg ell)
  have hagb : ∀ᵐ x ∂volume.restrict D,
      ‖gradient a x‖ ≤ |ell| * Real.exp (|ell| * C) * M := by
    filter_upwards [hPsib, hgradPsib, ae_restrict_mem ho.measurableSet] with x hx hGx hxD
    rw [hagrad x hxD, norm_smul, Real.norm_eq_abs, abs_mul,
      abs_of_pos (Real.exp_pos _)]
    have he : Real.exp (ell * Psi x) ≤ Real.exp (|ell| * C) := by
      apply Real.exp_le_exp.mpr
      calc
        ell * Psi x ≤ |ell * Psi x| := le_abs_self _
        _ = |ell| * |Psi x| := abs_mul _ _
        _ ≤ |ell| * C := mul_le_mul_of_nonneg_left
          (by simpa only [Real.norm_eq_abs] using hx) (abs_nonneg ell)
    exact mul_le_mul (mul_le_mul_of_nonneg_left he (abs_nonneg ell)) hGx
      (norm_nonneg _) (mul_nonneg (abs_nonneg ell) (Real.exp_pos _).le)
  have hv : HasH1Gradient D v Q := by
    have hetaH1 : HasH1Gradient D eta (gradient eta) :=
      hasH1Gradient_test heta hetac
    simpa only [v, Q, a] using hetaH1.c1_mul ho hb hc hn haC1 hab hagb
  have h := heigen v Q hv
  have hleft :
      (∫ x in D, Real.exp (-ell * Psi x) * inner ℝ (G x) (Q x)) =
        (∫ x in D, inner ℝ (G x) (gradient eta x)) +
          ell * ∫ x in D, eta x * inner ℝ (G x) (gradient Psi x) := by
    have hpoint : (fun x => Real.exp (-ell * Psi x) * inner ℝ (G x) (Q x))
        =ᵐ[volume.restrict D] fun x => inner ℝ (G x) (gradient eta x) +
          ell * (eta x * inner ℝ (G x) (gradient Psi x)) := by
      filter_upwards [ae_restrict_mem ho.measurableSet] with x hx
      dsimp only [Q, a]
      rw [hagrad x hx, inner_add_right, real_inner_smul_right,
        real_inner_smul_right]
      have hp := Real.exp_pos (ell * Psi x)
      rw [show -ell * Psi x = -(ell * Psi x) by ring, Real.exp_neg]
      field_simp [hp.ne']
      rw [real_inner_smul_right]
      ring
    rw [integral_congr_ae hpoint, integral_add]
    · rw [← integral_const_mul]
    · exact L2Raw.integrable_inner hu.2.1
        ((continuous_gradient (heta.of_le (by simp))).memLp_of_hasCompactSupport
          (compactSupport_gradient hetac))
    · have hgradPsiMeas := gradient_aestronglyMeasurable_of_contDiffOn ho hPsi
      have hetaLp : MemLp eta 2 (volume.restrict D) := test_memLp heta hetac
      have hvec : MemLp (fun x => eta x • gradient Psi x) 2
          (volume.restrict D) :=
        L2VectorMultiplier.memLp (gradient Psi) hgradPsiMeas hgradPsib hetaLp
      have hi := L2Raw.integrable_inner hu.2.1 hvec
      have hi' : Integrable
          (fun x => eta x * inner ℝ (G x) (gradient Psi x))
          (volume.restrict D) := by
        apply hi.congr
        exact Eventually.of_forall fun x => by
          change inner ℝ (G x) (eta x • gradient Psi x) =
            eta x * inner ℝ (G x) (gradient Psi x)
          rw [real_inner_smul_right]
      exact hi'.const_mul ell
  have hright :
      (∫ x in D, Real.exp (-ell * Psi x) * u x * v x) =
        ∫ x in D, u x * eta x := by
    apply integral_congr_ae
    exact Eventually.of_forall fun x => by
      dsimp only [v, a]
      have hp := Real.exp_pos (ell * Psi x)
      rw [show -ell * Psi x = -(ell * Psi x) by ring, Real.exp_neg]
      field_simp [hp.ne']
      <;> ring
  rwa [hleft, hright] at h


/-- The local cancellation theorem with the equation required only for
compactly supported H1 tests.  This is the form obtained by zero-extending a
test into the original full Neumann domain. -/
theorem exponential_test_cancellation_c1_of_compact_equation
    (ho : IsOpen D) (hb : Bornology.IsBounded D) (hc : Convex ℝ D)
    (hn : D.Nonempty)
    {Psi eta u : Space d → ℝ} {G : Space d → Space d}
    {C M ell lambda : ℝ}
    (hPsi : ContDiffOn ℝ 1 Psi D)
    (hPsib : ∀ᵐ x ∂volume.restrict D, ‖Psi x‖ ≤ C)
    (hgradPsib : ∀ᵐ x ∂volume.restrict D, ‖gradient Psi x‖ ≤ M)
    (heta : ContDiff ℝ ∞ eta) (hetac : HasCompactSupport eta)
    (hetas : tsupport eta ⊆ D)
    (hu : HasH1Gradient D u G)
    (heigen : ∀ (v : Space d → ℝ) (H : Space d → Space d),
      HasH1Gradient D v H → HasCompactSupport v → tsupport v ⊆ D →
      (∫ x in D, Real.exp (-ell * Psi x) * inner ℝ (G x) (H x)) =
        lambda * ∫ x in D, Real.exp (-ell * Psi x) * u x * v x) :
    (∫ x in D, inner ℝ (G x) (gradient eta x)) +
        ell * ∫ x in D, eta x * inner ℝ (G x) (gradient Psi x) =
      lambda * ∫ x in D, u x * eta x := by
  let a : Space d → ℝ := fun x => Real.exp (ell * Psi x)
  let v : Space d → ℝ := fun x => a x * eta x
  let Q : Space d → Space d := fun x =>
    a x • gradient eta x + eta x • gradient a x
  have haC1 : ContDiffOn ℝ 1 a D := by
    dsimp only [a]
    fun_prop
  have hagrad (x : Space d) (hx : x ∈ D) :
      gradient a x = (ell * Real.exp (ell * Psi x)) • gradient Psi x := by
    have hdPsi := ((hPsi.differentiableOn (by norm_num) x hx).differentiableAt
      (ho.mem_nhds hx)).hasFDerivAt
    have hd := (hdPsi.const_mul ell).exp
    apply ext_inner_right ℝ
    intro w
    rw [inner_gradient_left]
    change (fderiv ℝ (fun y => Real.exp (ell * Psi y)) x) w = _
    rw [hd.fderiv, real_inner_smul_left, inner_gradient_left]
    simp only [ContinuousLinearMap.smul_apply, smul_eq_mul]
    ring
  have hab : ∀ᵐ x ∂volume.restrict D,
      ‖a x‖ ≤ Real.exp (|ell| * C) := by
    filter_upwards [hPsib] with x hx
    dsimp only [a]
    rw [Real.norm_eq_abs, abs_of_pos (Real.exp_pos _)]
    apply Real.exp_le_exp.mpr
    calc
      ell * Psi x ≤ |ell * Psi x| := le_abs_self _
      _ = |ell| * |Psi x| := abs_mul _ _
      _ ≤ |ell| * C := mul_le_mul_of_nonneg_left (by simpa only [Real.norm_eq_abs] using hx)
        (abs_nonneg ell)
  have hagb : ∀ᵐ x ∂volume.restrict D,
      ‖gradient a x‖ ≤ |ell| * Real.exp (|ell| * C) * M := by
    filter_upwards [hPsib, hgradPsib, ae_restrict_mem ho.measurableSet] with x hx hGx hxD
    rw [hagrad x hxD, norm_smul, Real.norm_eq_abs, abs_mul,
      abs_of_pos (Real.exp_pos _)]
    have he : Real.exp (ell * Psi x) ≤ Real.exp (|ell| * C) := by
      apply Real.exp_le_exp.mpr
      calc
        ell * Psi x ≤ |ell * Psi x| := le_abs_self _
        _ = |ell| * |Psi x| := abs_mul _ _
        _ ≤ |ell| * C := mul_le_mul_of_nonneg_left
          (by simpa only [Real.norm_eq_abs] using hx) (abs_nonneg ell)
    exact mul_le_mul (mul_le_mul_of_nonneg_left he (abs_nonneg ell)) hGx
      (norm_nonneg _) (mul_nonneg (abs_nonneg ell) (Real.exp_pos _).le)
  have hv : HasH1Gradient D v Q := by
    have hetaH1 : HasH1Gradient D eta (gradient eta) :=
      hasH1Gradient_test heta hetac
    simpa only [v, Q, a] using hetaH1.c1_mul ho hb hc hn haC1 hab hagb
  have hvc : HasCompactSupport v := by
    dsimp only [v]
    exact hetac.mul_left
  have hvs : tsupport v ⊆ D := by
    dsimp only [v]
    exact tsupport_mul_subset_right.trans hetas
  have h := heigen v Q hv hvc hvs
  have hleft :
      (∫ x in D, Real.exp (-ell * Psi x) * inner ℝ (G x) (Q x)) =
        (∫ x in D, inner ℝ (G x) (gradient eta x)) +
          ell * ∫ x in D, eta x * inner ℝ (G x) (gradient Psi x) := by
    have hpoint : (fun x => Real.exp (-ell * Psi x) * inner ℝ (G x) (Q x))
        =ᵐ[volume.restrict D] fun x => inner ℝ (G x) (gradient eta x) +
          ell * (eta x * inner ℝ (G x) (gradient Psi x)) := by
      filter_upwards [ae_restrict_mem ho.measurableSet] with x hx
      dsimp only [Q, a]
      rw [hagrad x hx, inner_add_right, real_inner_smul_right,
        real_inner_smul_right]
      have hp := Real.exp_pos (ell * Psi x)
      rw [show -ell * Psi x = -(ell * Psi x) by ring, Real.exp_neg]
      field_simp [hp.ne']
      rw [real_inner_smul_right]
      ring
    rw [integral_congr_ae hpoint, integral_add]
    · rw [← integral_const_mul]
    · exact L2Raw.integrable_inner hu.2.1
        ((continuous_gradient (heta.of_le (by simp))).memLp_of_hasCompactSupport
          (compactSupport_gradient hetac))
    · have hgradPsiMeas := gradient_aestronglyMeasurable_of_contDiffOn ho hPsi
      have hetaLp : MemLp eta 2 (volume.restrict D) := test_memLp heta hetac
      have hvec : MemLp (fun x => eta x • gradient Psi x) 2
          (volume.restrict D) :=
        L2VectorMultiplier.memLp (gradient Psi) hgradPsiMeas hgradPsib hetaLp
      have hi := L2Raw.integrable_inner hu.2.1 hvec
      have hi' : Integrable
          (fun x => eta x * inner ℝ (G x) (gradient Psi x))
          (volume.restrict D) := by
        apply hi.congr
        exact Eventually.of_forall fun x => by
          change inner ℝ (G x) (eta x • gradient Psi x) =
            eta x * inner ℝ (G x) (gradient Psi x)
          rw [real_inner_smul_right]
      exact hi'.const_mul ell
  have hright :
      (∫ x in D, Real.exp (-ell * Psi x) * u x * v x) =
        ∫ x in D, u x * eta x := by
    apply integral_congr_ae
    exact Eventually.of_forall fun x => by
      dsimp only [v, a]
      have hp := Real.exp_pos (ell * Psi x)
      rw [show -ell * Psi x = -(ell * Psi x) by ring, Real.exp_neg]
      field_simp [hp.ne']
      <;> ring
  rwa [hleft, hright] at h

/-- Uniform scalar convergence passes every compact smooth weak-gradient
pairing.  The proof rewrites both pairings by distributional integration by
parts, so no convergence of the gradients is assumed. -/
theorem weak_gradient_pairing_tendsto_of_uniform
    (ho : IsOpen D) (hb : Bornology.IsBounded D)
    {u : ℕ → Space d → ℝ} {G : ℕ → Space d → Space d}
    {F : Space d → ℝ} {H V : Space d → Space d}
    (hu : ∀ n, HasH1Gradient D (u n) (G n))
    (hF : HasH1Gradient D F H)
    (huniform : TendstoUniformlyOn u F atTop D)
    (hV : ContDiff ℝ ∞ V) (hVc : HasCompactSupport V)
    (hVs : tsupport V ⊆ D) :
    Tendsto (fun n => ∫ x in D, inner ℝ (G n x) (V x)) atTop
      (𝓝 (∫ x in D, inner ℝ (H x) (V x))) := by
  letI : IsFiniteMeasure (volume.restrict D) :=
    ⟨by simpa using hb.measure_lt_top (μ := volume)⟩
  have herr := Sobolev.integral_error_of_uniform ho.measurableSet
    (fun n => (hu n).1) hF.1 huniform
  have hdiv : MemLp (coordinateDivergence V) 2 (volume.restrict D) :=
    bounded_continuous_memLp ho hb
      (coordinateDivergence_continuous (hV.of_le (by simp))).continuousOn
  have ht := L2Raw.integral_mul_tendsto (fun n => (hu n).1) hF.1 hdiv herr
  have heq : (fun n => ∫ x in D, inner ℝ (G n x) (V x)) =
      fun n => -(∫ x in D, u n x * coordinateDivergence V x) := by
    funext n
    exact weak_gradient_pairing_eq_neg_divergence ho hb (hu n) hV hVc hVs
  have heqF : (∫ x in D, inner ℝ (H x) (V x)) =
      -(∫ x in D, F x * coordinateDivergence V x) :=
    weak_gradient_pairing_eq_neg_divergence ho hb hF hV hVc hVs
  rw [heq, heqF]
  exact ht.neg

/-- A weak L2 limit of gradients is the actual distributional gradient of
the uniform scalar limit. -/
theorem weak_gradient_limit_of_uniform
    (ho : IsOpen D) (hb : Bornology.IsBounded D)
    {u : ℕ → Space d → ℝ} {G : ℕ → Space d → Space d}
    {F : Space d → ℝ} {H : Space d → Space d}
    (hu : ∀ n, HasH1Gradient D (u n) (G n))
    (hF : HasH1Gradient D F H)
    (huniform : TendstoUniformlyOn u F atTop D)
    {ns : ℕ → ℕ} (hns : StrictMono ns)
    {Z : Lp (Space d) 2 (volume.restrict D)}
    (hZ : HilbertWeak.WeakConverges
      (fun j => (hu (ns j)).2.1.toLp (G (ns j))) Z) :
    Z = hF.2.1.toLp H := by
  letI : IsFiniteMeasure (volume.restrict D) :=
    ⟨by simpa using hb.measure_lt_top (μ := volume)⟩
  have huniformSub : TendstoUniformlyOn (fun j => u (ns j)) F atTop D :=
    Metric.tendstoUniformlyOn_iff.mpr fun ε hε =>
      hns.tendsto_atTop.eventually
        (Metric.tendstoUniformlyOn_iff.mp huniform ε hε)
  have herr := Sobolev.integral_error_of_uniform ho.measurableSet
    (fun j => (hu (ns j)).1) hF.1 huniformSub
  have hpair : HasH1Gradient D F (fun x => Z x) := by
    refine ⟨hF.1, Lp.memLp Z, ?_⟩
    intro phi hphi hcompact hs v
    have hdphi := test_fderiv_memLp (K := D) hphi hcompact v
    have hscalar := L2Raw.integral_mul_tendsto
      (fun j => (hu (ns j)).1) hF.1 hdphi herr
    have htest : MemLp (fun x => phi x • v) 2 (volume.restrict D) :=
      (hphi.continuous.smul continuous_const).memLp_of_hasCompactSupport
        hcompact.smul_right
    have hgradient : Tendsto
        (fun j => ∫ x in D, inner ℝ (G (ns j) x) (phi x • v)) atTop
        (𝓝 (∫ x in D, inner ℝ (Z x) (phi x • v))) := by
      have hw := hZ (htest.toLp (fun x => phi x • v))
      have hZpair : inner ℝ Z (htest.toLp (fun x => phi x • v)) =
          ∫ x in D, inner ℝ (Z x) (phi x • v) := by
        rw [L2.inner_def]
        apply integral_congr_ae
        filter_upwards [htest.coeFn_toLp] with x hx
        rw [hx]
      rw [hZpair] at hw
      simpa only [L2Raw.inner_toLp] using hw
    have hgradient' : Tendsto
        (fun j => ∫ x in D, inner ℝ (G (ns j) x) v * phi x) atTop
        (𝓝 (∫ x in D, inner ℝ (Z x) v * phi x)) := by
      simpa only [real_inner_smul_right, mul_comm] using hgradient
    have heq (j : ℕ) :
        (∫ x in D, u (ns j) x * fderiv ℝ phi x v) =
          -(∫ x in D, inner ℝ (G (ns j) x) v * phi x) :=
      (hu (ns j)).2.2 phi hphi hcompact hs v
    exact tendsto_nhds_unique hscalar
      (hgradient'.neg.congr (fun j => (heq j).symm))
  have hae := hpair.unique hF ho
  apply Lp.ext
  exact hae.trans hF.2.1.coeFn_toLp.symm

/-- Local `C¹` transport limit from the compactly supported cancellation
identity actually used in the limiting argument.  This form is convenient
when the eigen-equation lives on a larger domain and the local test is
extended by zero. -/
theorem transport_of_stiff_cancellations_c1
    (hd : 0 < d) (ho : IsOpen D) (hb : Bornology.IsBounded D)
    (hc : Convex ℝ D) (hn : D.Nonempty)
    {Psi : Space d → ℝ} {C M : ℝ}
    (hPsi : ContDiffOn ℝ 1 Psi D)
    (hPsib : ∀ᵐ x ∂volume.restrict D, ‖Psi x‖ ≤ C)
    (hgradPsib : ∀ᵐ x ∂volume.restrict D, ‖gradient Psi x‖ ≤ M)
    {ell lambda : ℕ → ℝ} {lambda0 : ℝ}
    (hell : Tendsto ell atTop atTop)
    (hlambda : Tendsto lambda atTop (𝓝 lambda0))
    {u : ℕ → Space d → ℝ} {G : ℕ → Space d → Space d}
    {F : Space d → ℝ} {H : Space d → Space d}
    (hu : ∀ n, HasH1Gradient D (u n) (G n))
    (hF : HasH1Gradient D F H)
    (huniform : TendstoUniformlyOn u F atTop D)
    (hGbound : ∃ A : ℝ, ∀ n, ‖(hu n).2.1.toLp (G n)‖ ≤ A)
    (hcancel : ∀ n (eta : Space d → ℝ), ContDiff ℝ ∞ eta →
      HasCompactSupport eta → tsupport eta ⊆ D →
      (∫ x in D, inner ℝ (G n x) (gradient eta x)) +
          ell n * ∫ x in D, eta x * inner ℝ (G n x) (gradient Psi x) =
        lambda n * ∫ x in D, u n x * eta x) :
    ∀ᵐ x ∂volume.restrict D, inner ℝ (gradient Psi x) (H x) = 0 := by
  letI : IsFiniteMeasure (volume.restrict D) :=
    ⟨by simpa using hb.measure_lt_top (μ := volume)⟩
  let b : HilbertBasis (Fin d × ℕ) ℝ (Lp (Space d) 2 (volume.restrict D)) :=
    L2Coordinates.basis (volume.restrict D) (EuclideanSpace.basisFun (Fin d) ℝ)
      (Sobolev.convexSpectrum hd ho hb hc hn).basis
  obtain ⟨A, hA⟩ := hGbound
  obtain ⟨Z, ns, hns, hweak⟩ := HilbertWeak.exists_weak_subsequence b
    (fun n => (hu n).2.1.toLp (G n)) hA
  have hZ : Z = hF.2.1.toLp H :=
    weak_gradient_limit_of_uniform ho hb hu hF huniform hns hweak
  have hgradPsiMeas : AEStronglyMeasurable (gradient Psi)
      (volume.restrict D) :=
    gradient_aestronglyMeasurable_of_contDiffOn ho hPsi
  have hgradPsiLp : MemLp (gradient Psi) 2 (volume.restrict D) :=
    MemLp.of_bound hgradPsiMeas M hgradPsib
  have htransportInt : ∀ (eta : Space d → ℝ), ContDiff ℝ ∞ eta →
      HasCompactSupport eta → tsupport eta ⊆ D →
      (∫ x in D, eta x * inner ℝ (gradient Psi x) (H x)) = 0 := by
    intro eta heta hetac hetas
    have hetaLp : MemLp eta 2 (volume.restrict D) := test_memLp heta hetac
    have herr := Sobolev.integral_error_of_uniform ho.measurableSet
      (fun n => (hu n).1) hF.1 huniform
    have hvalueFull := L2Raw.integral_mul_tendsto
      (fun n => (hu n).1) hF.1 hetaLp herr
    have hvalue := hvalueFull.comp hns.tendsto_atTop
    have hgradEta : ContDiff ℝ ∞ (gradient eta) :=
      (InnerProductSpace.toDual ℝ (Space d)).symm.contDiff.comp
        (heta.fderiv_right (by simp))
    have hgradEtaSupport : tsupport (gradient eta) ⊆ D := by
      change tsupport
          ((InnerProductSpace.toDual ℝ (Space d)).symm ∘ fderiv ℝ eta) ⊆ D
      exact (tsupport_comp_subset
        (g := (InnerProductSpace.toDual ℝ (Space d)).symm) (by simp) _).trans
          ((tsupport_fderiv_subset ℝ).trans hetas)
    have hgradientFull := weak_gradient_pairing_tendsto_of_uniform ho hb hu hF
      huniform hgradEta (compactSupport_gradient hetac) hgradEtaSupport
    have hgradient := hgradientFull.comp hns.tendsto_atTop
    let V : Space d → Space d := fun x => eta x • gradient Psi x
    have hVLp : MemLp V 2 (volume.restrict D) :=
      L2VectorMultiplier.memLp (gradient Psi) hgradPsiMeas hgradPsib hetaLp
    have htransportWeak : Tendsto
        (fun j => ∫ x in D, eta x * inner ℝ (G (ns j) x) (gradient Psi x))
        atTop (𝓝 (∫ x in D, eta x * inner ℝ (H x) (gradient Psi x))) := by
      have hw := hweak (hVLp.toLp V)
      rw [hZ] at hw
      simpa only [L2Raw.inner_toLp, V, real_inner_smul_right] using hw
    have hcancel' (j : ℕ) := hcancel (ns j) eta heta hetac hetas
    let valueTerm : ℕ → ℝ := fun j => ∫ x in D, u (ns j) x * eta x
    let gradientTerm : ℕ → ℝ := fun j =>
      ∫ x in D, inner ℝ (G (ns j) x) (gradient eta x)
    let transportTerm : ℕ → ℝ := fun j =>
      ∫ x in D, eta x * inner ℝ (G (ns j) x) (gradient Psi x)
    have hlambdaSub : Tendsto (fun j => lambda (ns j)) atTop (𝓝 lambda0) :=
      hlambda.comp hns.tendsto_atTop
    have hellSub : Tendsto (fun j => ell (ns j)) atTop atTop :=
      hell.comp hns.tendsto_atTop
    have hnum : Tendsto
        (fun j => lambda (ns j) * valueTerm j - gradientTerm j) atTop
        (𝓝 (lambda0 * (∫ x in D, F x * eta x) -
          ∫ x in D, inner ℝ (H x) (gradient eta x))) := by
      exact (hlambdaSub.mul hvalue).sub hgradient
    have hquot : Tendsto
        (fun j => (lambda (ns j) * valueTerm j - gradientTerm j) / ell (ns j))
        atTop (𝓝 0) := hnum.div_atTop hellSub
    have hellne : ∀ᶠ j : ℕ in atTop, ell (ns j) ≠ 0 :=
      hellSub.eventually (eventually_gt_atTop (0 : ℝ)) |>.mono fun _ h => h.ne'
    have htransportZero : Tendsto transportTerm atTop (𝓝 0) := by
      apply hquot.congr'
      filter_upwards [hellne] with j hj
      dsimp only [valueTerm, gradientTerm, transportTerm]
      have hcancellation := hcancel' j
      apply (div_eq_iff hj).2
      linarith
    have htransportLimit : Tendsto transportTerm atTop
        (𝓝 (∫ x in D, eta x * inner ℝ (gradient Psi x) (H x))) := by
      have heq : (∫ x in D, eta x * inner ℝ (gradient Psi x) (H x)) =
          ∫ x in D, eta x * inner ℝ (H x) (gradient Psi x) := by
        apply integral_congr_ae
        exact Eventually.of_forall fun x => by
          change eta x * inner ℝ (gradient Psi x) (H x) =
            eta x * inner ℝ (H x) (gradient Psi x)
          rw [real_inner_comm]
      rw [heq]
      exact htransportWeak
    exact tendsto_nhds_unique htransportLimit htransportZero
  have hpairIntegrable : Integrable
      (fun x => inner ℝ (gradient Psi x) (H x)) (volume.restrict D) :=
    L2Raw.integrable_inner hgradPsiLp hF.2.1
  have hlocal := locallyIntegrableOn_of_locallyIntegrable_restrict
    (hpairIntegrable.locallyIntegrable)
  apply (ae_restrict_iff' ho.measurableSet).mpr
  apply ho.ae_eq_zero_of_integral_contDiff_smul_eq_zero hlocal
  intro eta heta hetac hetas
  have hset := htransportInt eta heta hetac hetas
  have heq : (∫ x, eta x • inner ℝ (gradient Psi x) (H x)) =
      ∫ x in D, eta x * inner ℝ (gradient Psi x) (H x) := by
    simpa only [smul_eq_mul] using
      (setIntegral_eq_integral_of_forall_compl_eq_zero (μ := volume)
        (f := fun x => eta x * inner ℝ (gradient Psi x) (H x)) (s := D)
        (fun x hx => by
          rw [image_eq_zero_of_notMem_tsupport (fun h => hx (hetas h))]
          simp)).symm
  rw [heq]
  exact hset

/-- Local transport from weighted weak equations required only for compactly
supported H1 tests.  Such equations are exactly what a surrounding-domain
Neumann equation supplies after zero extension. -/
theorem transport_of_stiff_compact_equations_c1
    (hd : 0 < d) (ho : IsOpen D) (hb : Bornology.IsBounded D)
    (hc : Convex ℝ D) (hn : D.Nonempty)
    {Psi : Space d → ℝ} {C M : ℝ}
    (hPsi : ContDiffOn ℝ 1 Psi D)
    (hPsib : ∀ᵐ x ∂volume.restrict D, ‖Psi x‖ ≤ C)
    (hgradPsib : ∀ᵐ x ∂volume.restrict D, ‖gradient Psi x‖ ≤ M)
    {ell lambda : ℕ → ℝ} {lambda0 : ℝ}
    (hell : Tendsto ell atTop atTop)
    (hlambda : Tendsto lambda atTop (𝓝 lambda0))
    {u : ℕ → Space d → ℝ} {G : ℕ → Space d → Space d}
    {F : Space d → ℝ} {H : Space d → Space d}
    (hu : ∀ n, HasH1Gradient D (u n) (G n))
    (hF : HasH1Gradient D F H)
    (huniform : TendstoUniformlyOn u F atTop D)
    (hGbound : ∃ A : ℝ, ∀ n, ‖(hu n).2.1.toLp (G n)‖ ≤ A)
    (heigen : ∀ n, ∀ (v : Space d → ℝ) (Q : Space d → Space d),
      HasH1Gradient D v Q → HasCompactSupport v → tsupport v ⊆ D →
      (∫ x in D, Real.exp (-ell n * Psi x) * inner ℝ (G n x) (Q x)) =
        lambda n * ∫ x in D, Real.exp (-ell n * Psi x) * u n x * v x) :
    ∀ᵐ x ∂volume.restrict D, inner ℝ (gradient Psi x) (H x) = 0 := by
  apply transport_of_stiff_cancellations_c1 hd ho hb hc hn hPsi hPsib
    hgradPsib hell hlambda hu hF huniform hGbound
  intro n eta heta hetac hetas
  exact exponential_test_cancellation_c1_of_compact_equation ho hb hc hn
    hPsi hPsib hgradPsib heta hetac hetas (hu n) (heigen n)

/-- Local `C¹` transport limit on a bounded convex region.  Uniform scalar
convergence and a uniform `L²` gradient bound supply a weakly convergent
gradient subsequence; the distributional gradient identity identifies its
limit with the gradient of `F`. -/
theorem transport_of_stiff_weak_equations_c1
    (hd : 0 < d) (ho : IsOpen D) (hb : Bornology.IsBounded D)
    (hc : Convex ℝ D) (hn : D.Nonempty)
    {Psi : Space d → ℝ} {C M : ℝ}
    (hPsi : ContDiffOn ℝ 1 Psi D)
    (hPsib : ∀ᵐ x ∂volume.restrict D, ‖Psi x‖ ≤ C)
    (hgradPsib : ∀ᵐ x ∂volume.restrict D, ‖gradient Psi x‖ ≤ M)
    {ell lambda : ℕ → ℝ} {lambda0 : ℝ}
    (hell : Tendsto ell atTop atTop)
    (hlambda : Tendsto lambda atTop (𝓝 lambda0))
    {u : ℕ → Space d → ℝ} {G : ℕ → Space d → Space d}
    {F : Space d → ℝ} {H : Space d → Space d}
    (hu : ∀ n, HasH1Gradient D (u n) (G n))
    (hF : HasH1Gradient D F H)
    (huniform : TendstoUniformlyOn u F atTop D)
    (hGbound : ∃ A : ℝ, ∀ n, ‖(hu n).2.1.toLp (G n)‖ ≤ A)
    (heigen : ∀ n, ∀ (v : Space d → ℝ) (Q : Space d → Space d),
      HasH1Gradient D v Q →
      (∫ x in D, Real.exp (-ell n * Psi x) * inner ℝ (G n x) (Q x)) =
        lambda n * ∫ x in D, Real.exp (-ell n * Psi x) * u n x * v x) :
    ∀ᵐ x ∂volume.restrict D, inner ℝ (gradient Psi x) (H x) = 0 := by
  letI : IsFiniteMeasure (volume.restrict D) :=
    ⟨by simpa using hb.measure_lt_top (μ := volume)⟩
  let b : HilbertBasis (Fin d × ℕ) ℝ (Lp (Space d) 2 (volume.restrict D)) :=
    L2Coordinates.basis (volume.restrict D) (EuclideanSpace.basisFun (Fin d) ℝ)
      (Sobolev.convexSpectrum hd ho hb hc hn).basis
  obtain ⟨A, hA⟩ := hGbound
  obtain ⟨Z, ns, hns, hweak⟩ := HilbertWeak.exists_weak_subsequence b
    (fun n => (hu n).2.1.toLp (G n)) hA
  have hZ : Z = hF.2.1.toLp H :=
    weak_gradient_limit_of_uniform ho hb hu hF huniform hns hweak
  have hgradPsiMeas : AEStronglyMeasurable (gradient Psi)
      (volume.restrict D) :=
    gradient_aestronglyMeasurable_of_contDiffOn ho hPsi
  have hgradPsiLp : MemLp (gradient Psi) 2 (volume.restrict D) :=
    MemLp.of_bound hgradPsiMeas M hgradPsib
  have htransportInt : ∀ (eta : Space d → ℝ), ContDiff ℝ ∞ eta →
      HasCompactSupport eta → tsupport eta ⊆ D →
      (∫ x in D, eta x * inner ℝ (gradient Psi x) (H x)) = 0 := by
    intro eta heta hetac hetas
    have hetaLp : MemLp eta 2 (volume.restrict D) := test_memLp heta hetac
    have herr := Sobolev.integral_error_of_uniform ho.measurableSet
      (fun n => (hu n).1) hF.1 huniform
    have hvalueFull := L2Raw.integral_mul_tendsto
      (fun n => (hu n).1) hF.1 hetaLp herr
    have hvalue := hvalueFull.comp hns.tendsto_atTop
    have hgradEta : ContDiff ℝ ∞ (gradient eta) :=
      (InnerProductSpace.toDual ℝ (Space d)).symm.contDiff.comp
        (heta.fderiv_right (by simp))
    have hgradEtaSupport : tsupport (gradient eta) ⊆ D := by
      change tsupport
          ((InnerProductSpace.toDual ℝ (Space d)).symm ∘ fderiv ℝ eta) ⊆ D
      exact (tsupport_comp_subset
        (g := (InnerProductSpace.toDual ℝ (Space d)).symm) (by simp) _).trans
          ((tsupport_fderiv_subset ℝ).trans hetas)
    have hgradientFull := weak_gradient_pairing_tendsto_of_uniform ho hb hu hF
      huniform hgradEta (compactSupport_gradient hetac) hgradEtaSupport
    have hgradient := hgradientFull.comp hns.tendsto_atTop
    let V : Space d → Space d := fun x => eta x • gradient Psi x
    have hVLp : MemLp V 2 (volume.restrict D) :=
      L2VectorMultiplier.memLp (gradient Psi) hgradPsiMeas hgradPsib hetaLp
    have htransportWeak : Tendsto
        (fun j => ∫ x in D, eta x * inner ℝ (G (ns j) x) (gradient Psi x))
        atTop (𝓝 (∫ x in D, eta x * inner ℝ (H x) (gradient Psi x))) := by
      have hw := hweak (hVLp.toLp V)
      rw [hZ] at hw
      simpa only [L2Raw.inner_toLp, V, real_inner_smul_right] using hw
    have hcancel (j : ℕ) := exponential_test_cancellation_c1 ho hb hc hn
      hPsi hPsib hgradPsib heta hetac (hu (ns j)) (heigen (ns j))
    let valueTerm : ℕ → ℝ := fun j => ∫ x in D, u (ns j) x * eta x
    let gradientTerm : ℕ → ℝ := fun j =>
      ∫ x in D, inner ℝ (G (ns j) x) (gradient eta x)
    let transportTerm : ℕ → ℝ := fun j =>
      ∫ x in D, eta x * inner ℝ (G (ns j) x) (gradient Psi x)
    have hlambdaSub : Tendsto (fun j => lambda (ns j)) atTop (𝓝 lambda0) :=
      hlambda.comp hns.tendsto_atTop
    have hellSub : Tendsto (fun j => ell (ns j)) atTop atTop :=
      hell.comp hns.tendsto_atTop
    have hnum : Tendsto
        (fun j => lambda (ns j) * valueTerm j - gradientTerm j) atTop
        (𝓝 (lambda0 * (∫ x in D, F x * eta x) -
          ∫ x in D, inner ℝ (H x) (gradient eta x))) := by
      exact (hlambdaSub.mul hvalue).sub hgradient
    have hquot : Tendsto
        (fun j => (lambda (ns j) * valueTerm j - gradientTerm j) / ell (ns j))
        atTop (𝓝 0) := hnum.div_atTop hellSub
    have hellne : ∀ᶠ j : ℕ in atTop, ell (ns j) ≠ 0 :=
      hellSub.eventually (eventually_gt_atTop (0 : ℝ)) |>.mono fun _ h => h.ne'
    have htransportZero : Tendsto transportTerm atTop (𝓝 0) := by
      apply hquot.congr'
      filter_upwards [hellne] with j hj
      dsimp only [valueTerm, gradientTerm, transportTerm]
      have hcancel' := hcancel j
      apply (div_eq_iff hj).2
      linarith
    have htransportLimit : Tendsto transportTerm atTop
        (𝓝 (∫ x in D, eta x * inner ℝ (gradient Psi x) (H x))) := by
      have heq : (∫ x in D, eta x * inner ℝ (gradient Psi x) (H x)) =
          ∫ x in D, eta x * inner ℝ (H x) (gradient Psi x) := by
        apply integral_congr_ae
        exact Eventually.of_forall fun x => by
          change eta x * inner ℝ (gradient Psi x) (H x) =
            eta x * inner ℝ (H x) (gradient Psi x)
          rw [real_inner_comm]
      rw [heq]
      exact htransportWeak
    exact tendsto_nhds_unique htransportLimit htransportZero
  have hpairIntegrable : Integrable
      (fun x => inner ℝ (gradient Psi x) (H x)) (volume.restrict D) :=
    L2Raw.integrable_inner hgradPsiLp hF.2.1
  have hlocal := locallyIntegrableOn_of_locallyIntegrable_restrict
    (hpairIntegrable.locallyIntegrable)
  apply (ae_restrict_iff' ho.measurableSet).mpr
  apply ho.ae_eq_zero_of_integral_contDiff_smul_eq_zero hlocal
  intro eta heta hetac hetas
  have hset := htransportInt eta heta hetac hetas
  have heq : (∫ x, eta x • inner ℝ (gradient Psi x) (H x)) =
      ∫ x in D, eta x * inner ℝ (gradient Psi x) (H x) := by
    simpa only [smul_eq_mul] using
      (setIntegral_eq_integral_of_forall_compl_eq_zero (μ := volume)
        (f := fun x => eta x * inner ℝ (gradient Psi x) (H x)) (s := D)
        (fun x hx => by
          rw [image_eq_zero_of_notMem_tsupport (fun h => hx (hetas h))]
          simp)).symm
  rw [heq]
  exact hset

/-- The stiff exponential weak equations force the limiting scalar to be a
distributional first integral of the stiff potential. -/
theorem transport_of_stiff_weak_equations
    (ho : IsOpen D) (hb : Bornology.IsBounded D)
    {Psi : Space d → ℝ} (hPsi : ContDiff ℝ ∞ Psi)
    {ell lambda : ℕ → ℝ} {lambda0 : ℝ}
    (hell : Tendsto ell atTop atTop)
    (hlambda : Tendsto lambda atTop (𝓝 lambda0))
    {u : ℕ → Space d → ℝ} {G : ℕ → Space d → Space d}
    {F : Space d → ℝ} {H : Space d → Space d}
    (hu : ∀ n, HasH1Gradient D (u n) (G n))
    (hF : HasH1Gradient D F H)
    (huniform : TendstoUniformlyOn u F atTop D)
    (heigen : ∀ n, ∀ (v : Space d → ℝ) (Q : Space d → Space d),
      HasH1Gradient D v Q →
      (∫ x in D, Real.exp (-ell n * Psi x) * inner ℝ (G n x) (Q x)) =
        lambda n * ∫ x in D, Real.exp (-ell n * Psi x) * u n x * v x) :
    ∀ᵐ x ∂volume.restrict D, inner ℝ (gradient Psi x) (H x) = 0 := by
  letI : IsFiniteMeasure (volume.restrict D) :=
    ⟨by simpa using hb.measure_lt_top (μ := volume)⟩
  have hgradPsi : ContDiff ℝ ∞ (gradient Psi) :=
    (InnerProductSpace.toDual ℝ (Space d)).symm.contDiff.comp
      (hPsi.fderiv_right (by simp))
  have hgradPsiLp : MemLp (gradient Psi) 2 (volume.restrict D) :=
    bounded_continuous_memLp ho hb hgradPsi.continuous.continuousOn
  have htransportInt : ∀ (eta : Space d → ℝ), ContDiff ℝ ∞ eta →
      HasCompactSupport eta → tsupport eta ⊆ D →
      (∫ x in D, eta x * inner ℝ (gradient Psi x) (H x)) = 0 := by
    intro eta heta hetac hetas
    have hetaLp : MemLp eta 2 (volume.restrict D) := test_memLp heta hetac
    have herr := Sobolev.integral_error_of_uniform ho.measurableSet
      (fun n => (hu n).1) hF.1 huniform
    have hvalue := L2Raw.integral_mul_tendsto
      (fun n => (hu n).1) hF.1 hetaLp herr
    have hgradEta : ContDiff ℝ ∞ (gradient eta) :=
      (InnerProductSpace.toDual ℝ (Space d)).symm.contDiff.comp
        (heta.fderiv_right (by simp))
    have hgradEtaSupport : tsupport (gradient eta) ⊆ D := by
      change tsupport
          ((InnerProductSpace.toDual ℝ (Space d)).symm ∘ fderiv ℝ eta) ⊆ D
      exact (tsupport_comp_subset
        (g := (InnerProductSpace.toDual ℝ (Space d)).symm) (by simp) _).trans
          ((tsupport_fderiv_subset ℝ).trans hetas)
    have hgradient := weak_gradient_pairing_tendsto_of_uniform ho hb hu hF
      huniform hgradEta (compactSupport_gradient hetac) hgradEtaSupport
    let V : Space d → Space d := fun x => eta x • gradient Psi x
    have hVsmooth : ContDiff ℝ ∞ V := by
      dsimp only [V]
      exact heta.smul hgradPsi
    have hVcompact : HasCompactSupport V := by
      dsimp only [V]
      exact hetac.smul_right
    have hVsupport : tsupport V ⊆ D := by
      exact (tsupport_smul_subset_left eta (gradient Psi)).trans hetas
    have htransport := weak_gradient_pairing_tendsto_of_uniform ho hb hu hF
      huniform hVsmooth hVcompact hVsupport
    have hcancel (n : ℕ) := exponential_test_cancellation hPsi heta hetac hetas
      (hu n) (heigen n)
    let valueTerm : ℕ → ℝ := fun n => ∫ x in D, u n x * eta x
    let gradientTerm : ℕ → ℝ := fun n =>
      ∫ x in D, inner ℝ (G n x) (gradient eta x)
    let transportTerm : ℕ → ℝ := fun n =>
      ∫ x in D, eta x * inner ℝ (G n x) (gradient Psi x)
    have hnum : Tendsto
        (fun n => lambda n * valueTerm n - gradientTerm n) atTop
        (𝓝 (lambda0 * (∫ x in D, F x * eta x) -
          ∫ x in D, inner ℝ (H x) (gradient eta x))) := by
      exact (hlambda.mul hvalue).sub hgradient
    have hquot : Tendsto
        (fun n => (lambda n * valueTerm n - gradientTerm n) / ell n)
        atTop (𝓝 0) := hnum.div_atTop hell
    have hellne : ∀ᶠ n : ℕ in atTop, ell n ≠ 0 :=
      hell.eventually (eventually_gt_atTop (0 : ℝ)) |>.mono fun _ h => h.ne'
    have htransportZero : Tendsto transportTerm atTop (𝓝 0) := by
      apply hquot.congr'
      filter_upwards [hellne] with n hn
      dsimp only [valueTerm, gradientTerm, transportTerm]
      have hc := hcancel n
      apply (div_eq_iff hn).2
      linarith
    have htransportLimit : Tendsto transportTerm atTop
        (𝓝 (∫ x in D, eta x * inner ℝ (gradient Psi x) (H x))) := by
      have htarget : (∫ x in D, eta x * inner ℝ (gradient Psi x) (H x)) =
          ∫ x in D, inner ℝ (H x) (V x) := by
        apply integral_congr_ae
        exact Eventually.of_forall fun x => by
          dsimp only [V]
          rw [real_inner_smul_right, real_inner_comm (gradient Psi x)]
      rw [htarget]
      apply htransport.congr'
      filter_upwards with n
      dsimp only [transportTerm, V]
      apply integral_congr_ae
      exact Eventually.of_forall fun x => by
        change inner ℝ (G n x) (eta x • gradient Psi x) =
          eta x * inner ℝ (G n x) (gradient Psi x)
        rw [real_inner_smul_right]
    exact tendsto_nhds_unique htransportLimit htransportZero
  have hpairIntegrable : Integrable
      (fun x => inner ℝ (gradient Psi x) (H x)) (volume.restrict D) :=
    L2Raw.integrable_inner hgradPsiLp hF.2.1
  have hlocal := locallyIntegrableOn_of_locallyIntegrable_restrict
    (hpairIntegrable.locallyIntegrable)
  apply (ae_restrict_iff' ho.measurableSet).mpr
  apply ho.ae_eq_zero_of_integral_contDiff_smul_eq_zero hlocal
  intro eta heta hetac hetas
  have hset := htransportInt eta heta hetac hetas
  have heq : (∫ x, eta x • inner ℝ (gradient Psi x) (H x)) =
      ∫ x in D, eta x * inner ℝ (gradient Psi x) (H x) := by
    simpa only [smul_eq_mul] using
      (setIntegral_eq_integral_of_forall_compl_eq_zero (μ := volume)
        (f := fun x => eta x * inner ℝ (gradient Psi x) (H x)) (s := D)
        (fun x hx => by
          rw [image_eq_zero_of_notMem_tsupport (fun h => hx (hetas h))]
          simp)).symm
  rw [heq]
  exact hset

end HotSpots.WeakTransport
