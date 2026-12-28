import HotSpots.Spectrum.GroundState.ContinuousWeakStrongMinimum
import HotSpots.Sobolev.Approximation.BoundedGradientRepresentative
import HotSpots.Barrel.OuterTrace.ClosureOrderBounds

/-! Pointwise positivity and maximum-one normalization for nonnegative weak
eigenpairs, with either a supplied continuous representative or an essential
weak-gradient bound. -/

noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 800000
open MeasureTheory Set Metric Filter InnerProductSpace
open scoped Topology ContDiff NNReal ENNReal

namespace HotSpots

variable {d : ℕ} {D : Set (Space d)} {U u : Space d → ℝ}
  {G : Space d → Space d} {K L : ℝ≥0} {lambda : ℝ}

/-- Nonzeroness of the actual weak pair implies nonzeroness of its scalar
class; the weak gradient cannot carry an independent nonzero component. -/
theorem scalar_ae_ne_zero_of_pair_ne
    (hD : IsOpen D) (hu : HasH1Gradient D u G)
    (hne : Sobolev.ofHasH1Gradient hu ≠ 0) :
    ¬u =ᵐ[volume.restrict D] (fun _ => 0) := by
  intro hzero
  apply hne
  apply Sobolev.scalarMap_injective hD
  rw [map_zero]
  apply Lp.ext
  exact (Sobolev.scalar_ofHasH1Gradient hu).trans
    (hzero.trans (Lp.coeFn_zero ℝ 2 (volume.restrict D)).symm)

/-- Scaling preserves a weighted weak identity on an arbitrary supplied test
class.  In particular, this applies without change to larger full or mixed
actual test spaces. -/
theorem weighted_weak_identity_smul
    {w : Space d → ℝ}
    {Test : (Space d → ℝ) → (Space d → Space d) → Prop}
    (hidentity : ∀ phi H, Test phi H →
      (∫ x in D, w x * inner ℝ (G x) (H x)) =
        lambda * ∫ x in D, w x * u x * phi x)
    (c : ℝ) :
    ∀ phi H, Test phi H →
      (∫ x in D, w x * inner ℝ ((c • G) x) (H x)) =
        lambda * ∫ x in D, w x * (c • u) x * phi x := by
  intro phi H htest
  calc
    (∫ x in D, w x * inner ℝ ((c • G) x) (H x)) =
        ∫ x in D, c * (w x * inner ℝ (G x) (H x)) := by
          apply integral_congr_ae
          exact Eventually.of_forall fun x => by
            simp only [Pi.smul_apply, real_inner_smul_left]
            ring
    _ = c * ∫ x in D, w x * inner ℝ (G x) (H x) :=
      integral_const_mul c (fun x : Space d => w x * inner ℝ (G x) (H x))
    _ = c * (lambda * ∫ x in D, w x * u x * phi x) := by
      rw [hidentity phi H htest]
    _ = lambda * (c * ∫ x in D, w x * u x * phi x) := by ring
    _ = lambda * ∫ x in D, c * (w x * u x * phi x) := by
      rw [integral_const_mul]
    _ = lambda * ∫ x in D, w x * (c • u) x * phi x := by
      congr 1
      apply integral_congr_ae
      exact Eventually.of_forall fun x => by
        simp only [Pi.smul_apply, smul_eq_mul]
        ring

/-- The continuous-representative branch of the ground-state bridge. -/
theorem continuous_ground_positive
    (hd : 0 < d) (hD : IsBoundedConvexDomain D)
    (hU : LipschitzOnWith K U D)
    (hu : HasH1Gradient D u G) (hucont : ContinuousOn u D)
    (hunonneg : ∀ᵐ x ∂volume.restrict D, 0 ≤ u x)
    (hunonzero : ¬u =ᵐ[volume.restrict D] (fun _ => 0))
    (hlambda : 0 ≤ lambda)
    (heigen : ∀ (phi : Space d → ℝ), ContDiff ℝ ∞ phi →
      HasCompactSupport phi → tsupport phi ⊆ D →
      (∫ x in D, Real.exp (-U x) * inner ℝ (G x) (gradient phi x)) =
        lambda * ∫ x in D, Real.exp (-U x) * u x * phi x) :
    ∀ x ∈ D, 0 < u x := by
  have hsuper : ∀ (phi : Space d → ℝ), ContDiff ℝ ∞ phi →
      HasCompactSupport phi → tsupport phi ⊆ D →
      (∀ x, 0 ≤ phi x) →
      0 ≤ ∫ x in D, Real.exp (-U x) * inner ℝ (G x) (gradient phi x) := by
    intro phi hphi hsupp hsub hphi0
    rw [heigen phi hphi hsupp hsub]
    apply mul_nonneg hlambda
    apply integral_nonneg_of_ae
    filter_upwards [hunonneg] with x hx
    exact mul_nonneg (mul_nonneg (Real.exp_pos _).le hx) (hphi0 x)
  rcases continuous_weak_strong_minimum hd hD hU hu hucont hunonneg hsuper with
    hzero | hpositive
  · exfalso
    apply hunonzero
    filter_upwards [ae_restrict_mem hD.2.1.measurableSet] with x hx
    exact hzero x hx
  · exact hpositive

/-- An essential gradient bound constructs the unique Lipschitz closure
representative, proves its interior and closure signs, and normalizes its
attained positive maximum while preserving the same eigenidentity. -/
theorem bounded_gradient_ground_bridge
    (hd : 0 < d) (hD : IsBoundedConvexDomain D)
    (hU : LipschitzOnWith K U D)
    (hu : HasH1Gradient D u G)
    (hunonneg : ∀ᵐ x ∂volume.restrict D, 0 ≤ u x)
    (hunonzero : ¬u =ᵐ[volume.restrict D] (fun _ => 0))
    (hlambda : 0 ≤ lambda)
    (heigen : ∀ (phi : Space d → ℝ), ContDiff ℝ ∞ phi →
      HasCompactSupport phi → tsupport phi ⊆ D →
      (∫ x in D, Real.exp (-U x) * inner ℝ (G x) (gradient phi x)) =
        lambda * ∫ x in D, Real.exp (-U x) * u x * phi x)
    (hG : ∀ᵐ x ∂volume.restrict D, ‖G x‖ ≤ (L : ℝ)) :
    ∃ F : Space d → ℝ, ∃ M : ℝ,
      LipschitzOnWith L F (closure D) ∧
      u =ᵐ[volume.restrict D] F ∧
      (∀ H : Space d → ℝ, ContinuousOn H (closure D) →
        u =ᵐ[volume.restrict D] H → EqOn F H (closure D)) ∧
      (∀ x ∈ D, 0 < F x) ∧
      (∀ x ∈ closure D, 0 ≤ F x) ∧
      M = maxOn (closure D) F ∧ 0 < M ∧
      maxOn (closure D) (fun x => F x / M) = 1 ∧
      HasH1Gradient D (fun x => F x / M) (fun x => M⁻¹ • G x) ∧
      (∀ (phi : Space d → ℝ), ContDiff ℝ ∞ phi →
        HasCompactSupport phi → tsupport phi ⊆ D →
        (∫ x in D, Real.exp (-U x) *
            inner ℝ (M⁻¹ • G x) (gradient phi x)) =
          lambda * ∫ x in D, Real.exp (-U x) * (F x / M) * phi x) := by
  obtain ⟨F, hFLip, hrep, hunique, _, _, _⟩ :=
    Sobolev.bounded_gradient_representative hD.2.1 hD.2.2.1 hD.2.2.2 hD.1 hu hG
  have huF : HasH1Gradient D F G :=
    hu.congr hrep (Eventually.of_forall fun _ => rfl)
  have hFnonneg : ∀ᵐ x ∂volume.restrict D, 0 ≤ F x := by
    filter_upwards [hunonneg, hrep] with x hx hxu
    rwa [← hxu]
  have hFnonzero : ¬F =ᵐ[volume.restrict D] (fun _ => 0) := by
    intro hzero
    exact hunonzero (hrep.trans hzero)
  have heigenF : ∀ (phi : Space d → ℝ), ContDiff ℝ ∞ phi →
      HasCompactSupport phi → tsupport phi ⊆ D →
      (∫ x in D, Real.exp (-U x) * inner ℝ (G x) (gradient phi x)) =
        lambda * ∫ x in D, Real.exp (-U x) * F x * phi x := by
    intro phi hphi hsupp hsub
    calc
      _ = lambda * ∫ x in D, Real.exp (-U x) * u x * phi x :=
        heigen phi hphi hsupp hsub
      _ = lambda * ∫ x in D, Real.exp (-U x) * F x * phi x := by
        congr 1
        apply integral_congr_ae
        filter_upwards [hrep] with x hx
        rw [hx]
  have hFpos : ∀ x ∈ D, 0 < F x :=
    continuous_ground_positive hd hD hU huF
      (hFLip.continuousOn.mono subset_closure) hFnonneg hFnonzero hlambda heigenF
  have hFclosure : ∀ x ∈ closure D, 0 ≤ F x :=
    DomainBasics.closure_nonneg_of_ae hD.2.1 hFLip.continuousOn hFnonneg
  let M : ℝ := maxOn (closure D) F
  have hcompact : IsCompact (closure D) := hD.2.2.1.isCompact_closure
  have hclosure_ne : (closure D).Nonempty := hD.1.mono subset_closure
  have hMupper : ∀ x ∈ closure D, F x ≤ M := by
    intro x hx
    exact (DomainBasics.maxOn_isLUB hcompact hclosure_ne
      hFLip.continuousOn).1 (mem_image_of_mem F hx)
  obtain ⟨xM, hxM, hxMeq⟩ :=
    DomainBasics.maxOn_attained hcompact hclosure_ne hFLip.continuousOn
  have hxMeq' : F xM = M := by simpa only [M] using hxMeq
  obtain ⟨a, haD⟩ := hD.1
  have hMpos : 0 < M :=
    (hFpos a haD).trans_le (hMupper a (subset_closure haD))
  have hnormalized : maxOn (closure D) (fun x => F x / M) = 1 := by
    have hcont : ContinuousOn (fun x => F x / M) (closure D) :=
      hFLip.continuousOn.div_const M
    obtain ⟨z, hz, hzmax⟩ :=
      DomainBasics.maxOn_attained hcompact hclosure_ne hcont
    apply le_antisymm
    · rw [← hzmax]
      exact (div_le_one hMpos).mpr (hMupper z hz)
    · have hbound := (DomainBasics.maxOn_isLUB hcompact hclosure_ne hcont).1
          (mem_image_of_mem (fun x => F x / M) hxM)
      simpa only [hxMeq', div_self hMpos.ne'] using hbound
  have huNorm : HasH1Gradient D (fun x => F x / M) (fun x => M⁻¹ • G x) := by
    apply (huF.smul M⁻¹).congr
    · exact Eventually.of_forall fun x => by
        simp only [Pi.smul_apply, smul_eq_mul, div_eq_mul_inv]
        ring
    · exact Eventually.of_forall fun _ => rfl
  have heigenNorm : ∀ (phi : Space d → ℝ), ContDiff ℝ ∞ phi →
      HasCompactSupport phi → tsupport phi ⊆ D →
      (∫ x in D, Real.exp (-U x) *
          inner ℝ (M⁻¹ • G x) (gradient phi x)) =
        lambda * ∫ x in D, Real.exp (-U x) * (F x / M) * phi x := by
    intro phi hphi hsupp hsub
    have hscaled := weighted_weak_identity_smul
      (D := D) (w := fun x => Real.exp (-U x))
      (G := G) (u := F) (lambda := lambda)
      (Test := fun phi H => H = gradient phi ∧ ContDiff ℝ ∞ phi ∧
        HasCompactSupport phi ∧ tsupport phi ⊆ D)
      (fun phi H ht => by rw [ht.1]; exact heigenF phi ht.2.1 ht.2.2.1 ht.2.2.2)
      M⁻¹ phi (gradient phi) ⟨rfl, hphi, hsupp, hsub⟩
    simpa only [Pi.smul_apply, smul_eq_mul, div_eq_mul_inv, mul_comm] using hscaled
  exact ⟨F, M, hFLip, hrep, hunique, hFpos, hFclosure, rfl, hMpos,
    hnormalized, huNorm, heigenNorm⟩

end HotSpots
