import HotSpots.Spectrum.GroundState.GroundPointwiseBridge
import HotSpots.Sobolev.Cylinder.CylinderGraphReflection
import HotSpots.Sobolev.Cylinder.SymmetricHalfRepresentatives
import HotSpots.Wings.Confinement.SlabTraceEstimates

/-! Pointwise oddness and signed-maximum normalization for an actual
full eigenpair on a symmetric product cylinder. -/

noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 800000
open MeasureTheory Set Metric Filter InnerProductSpace
open scoped Topology ContDiff NNReal ENNReal

namespace HotSpots

namespace Cylinder

variable {n : ℕ} {A : ℝ} {B : Set (Space n)}

theorem reflection_maps_closure_symmetric_slab :
    MapsTo (reflection n) (closure (slab (-A) A B))
      (closure (slab (-A) A B)) := by
  have himage : reflection n '' slab (-A) A B = slab (-A) A B := by
    ext z
    constructor
    · rintro ⟨x, hx, rfl⟩
      change x ∈ reflection n ⁻¹' slab (-A) A B
      rwa [reflection_symmetric_slab]
    · intro hz
      refine ⟨reflection n z, ?_, reflection_involutive n z⟩
      change z ∈ reflection n ⁻¹' slab (-A) A B
      rwa [reflection_symmetric_slab]
  intro z hz
  have hi : reflection n z ∈ closure (reflection n '' slab (-A) A B) :=
    image_closure_subset_closure_image (reflection n).continuous ⟨z, hz, rfl⟩
  rwa [himage] at hi

theorem continuous_odd_on_closure
    (ho : IsOpen B) {u F : Space (n + 1) → ℝ}
    (hF : ContinuousOn F (closure (slab (-A) A B)))
    (hrep : u =ᵐ[volume.restrict (slab (-A) A B)] F)
    (hodd : (fun z => u (reflection n z)) =ᵐ[volume.restrict (slab (-A) A B)]
      (fun z => -u z)) :
    ∀ z ∈ closure (slab (-A) A B), F (reflection n z) = -F z := by
  have href := (reflection_preserving A B).quasiMeasurePreserving.ae_eq hrep
  have hae : (fun z => F (reflection n z)) =ᵐ[volume.restrict (slab (-A) A B)]
      (fun z => -F z) := by
    filter_upwards [href, hodd, hrep] with z hzR hzOdd hzRep
    simp only [Function.comp_apply] at hzR
    rw [← hzR, hzOdd, hzRep]
  exact DomainBasics.continuous_representatives_agree (slab_open ho)
    (hF.comp (reflection n).continuous.continuousOn
      reflection_maps_closure_symmetric_slab)
    hF.neg hae

theorem ae_ne_zero_on_positive_of_odd
    (hA : 0 < A) {u : Space (n + 1) → ℝ}
    (hodd : (fun z => u (reflection n z)) =ᵐ[volume.restrict (slab (-A) A B)]
      (fun z => -u z))
    (hne : ¬u =ᵐ[volume.restrict (slab (-A) A B)] (fun _ => 0)) :
    ¬u =ᵐ[volume.restrict (domain A B)] (fun _ => 0) := by
  intro hzero
  apply hne
  apply slab_ae_of_halves (a := -A) (c := 0) (b := A)
    (neg_nonpos.mpr hA.le) hA.le
  · have href :=
      (reflection_positive_preserving A B).quasiMeasurePreserving.ae_eq hzero
    have hodd' := hodd.filter_mono
      (ae_mono (Measure.restrict_mono
        (slab_mono (a := -A) (b := 0) (c := -A) (e := A) le_rfl hA.le) le_rfl))
    filter_upwards [href, hodd'] with z hzR hzOdd
    simp only [Function.comp_apply] at hzR
    rw [hzOdd] at hzR
    linarith
  · exact hzero

end Cylinder

variable {d : ℕ} {D : Set (Space d)} {lambda M : ℝ}
  {u F : Space d → ℝ}

theorem isNeumannEigenfunction_div_ae
    (hM : M ≠ 0)
    (hrep : u =ᵐ[volume.restrict D] F)
    (hu : IsNeumannEigenfunction D lambda u) :
    IsNeumannEigenfunction D lambda (fun x => F x / M) := by
  obtain ⟨hpos, G, hG, heigen⟩ := hu
  have hGF : HasH1Gradient D F G :=
    hG.congr hrep (Eventually.of_forall fun _ => rfl)
  have hnorm : HasH1Gradient D (fun x => F x / M) (fun x => M⁻¹ • G x) := by
    apply (hGF.smul M⁻¹).congr
    · exact Eventually.of_forall fun x => by
        simp only [Pi.smul_apply, smul_eq_mul, div_eq_mul_inv]
        ring
    · exact Eventually.of_forall fun _ => rfl
  refine ⟨?_, fun x => M⁻¹ • G x, hnorm, ?_⟩
  · have hi : (∫ x in D, (F x / M) ^ 2) =
        (M⁻¹) ^ 2 * ∫ x in D, (u x) ^ 2 := by
      rw [← integral_const_mul]
      apply integral_congr_ae
      filter_upwards [hrep] with x hx
      rw [← hx]
      simp only [div_eq_mul_inv]
      ring
    rw [hi]
    exact mul_pos (sq_pos_of_ne_zero (inv_ne_zero hM)) hpos
  · intro v H hv
    have heigenF : (∫ x in D, inner ℝ (G x) (H x)) =
        lambda * ∫ x in D, F x * v x := by
      calc
        _ = lambda * ∫ x in D, u x * v x := heigen v H hv
        _ = _ := by
          congr 1
          apply integral_congr_ae
          filter_upwards [hrep] with x hx
          rw [← hx]
    calc
      (∫ x in D, inner ℝ (M⁻¹ • G x) (H x)) =
          ∫ x in D, M⁻¹ * inner ℝ (G x) (H x) := by
            apply integral_congr_ae
            exact Eventually.of_forall fun x => real_inner_smul_left _ _ _
      _ = M⁻¹ * ∫ x in D, inner ℝ (G x) (H x) := integral_const_mul _ _
      _ = M⁻¹ * (lambda * ∫ x in D, F x * v x) := by rw [heigenF]
      _ = lambda * ∫ x in D, M⁻¹ * (F x * v x) := by
        rw [integral_const_mul]
        ring
      _ = lambda * ∫ x in D, (F x / M) * v x := by
        congr 1
        apply integral_congr_ae
        exact Eventually.of_forall fun x => by
          simp only [div_eq_mul_inv]
          ring

theorem isFirstNeumannEigenfunction_div_ae
    (hM : M ≠ 0)
    (hrep : u =ᵐ[volume.restrict D] F)
    (hu : IsFirstNeumannEigenfunction D lambda u) :
    IsFirstNeumannEigenfunction D lambda (fun x => F x / M) :=
  ⟨hu.1, isNeumannEigenfunction_div_ae hM hrep hu.2.1, hu.2.2⟩

theorem isSimpleFirstNeumannEigenfunction_div_ae
    (hM : M ≠ 0)
    (hrep : u =ᵐ[volume.restrict D] F)
    (hu : IsSimpleFirstNeumannEigenfunction D lambda u) :
    IsSimpleFirstNeumannEigenfunction D lambda (fun x => F x / M) := by
  refine ⟨isFirstNeumannEigenfunction_div_ae hM hrep hu.1, ?_⟩
  intro v hv
  obtain ⟨c, hc⟩ := hu.2 v hv
  refine ⟨c * M, ?_⟩
  filter_upwards [hc, hrep] with x hxv hxu
  rw [hxv, hxu]
  field_simp

namespace Cylinder

variable {n : ℕ} {A : ℝ} {B : Set (Space n)}
  {U u : Space (n + 1) → ℝ} {G : Space (n + 1) → Space (n + 1)}
  {K L : ℝ≥0} {lambda : ℝ}

/-- The pointwise and normalization bridge for an odd actual full
eigenpair on a symmetric product cylinder. -/
theorem odd_eigenfunction_normalization
    (hA : 0 < A) (ho : IsOpen B) (hb : Bornology.IsBounded B)
    (hc : Convex ℝ B) (hn : B.Nonempty)
    (hU : LipschitzOnWith K U (slab (-A) A B))
    (hUsym : ∀ z, U (reflection n z) = U z)
    (hu : HasH1Gradient (slab (-A) A B) u G)
    (hunonzero : Sobolev.ofHasH1Gradient hu ≠ 0)
    (hlambda : 0 ≤ lambda)
    (heigen : ∀ (v : Space (n + 1) → ℝ) (H : Space (n + 1) → Space (n + 1)),
      HasH1Gradient (slab (-A) A B) v H →
      (∫ z in slab (-A) A B, Real.exp (-U z) * inner ℝ (G z) (H z)) =
        lambda * ∫ z in slab (-A) A B, Real.exp (-U z) * u z * v z)
    (hodd : (fun z => u (reflection n z)) =ᵐ[volume.restrict (slab (-A) A B)]
      (fun z => -u z))
    (hunonneg : ∀ᵐ z ∂volume.restrict (domain A B), 0 ≤ u z)
    (hG : ∀ᵐ z ∂volume.restrict (slab (-A) A B), ‖G z‖ ≤ (L : ℝ)) :
    ∃ F : Space (n + 1) → ℝ, ∃ M : ℝ,
      ∃ W : WeightedSobolev.Weight (slab (-A) A B),
      (fun z => (W.density z : ℝ)) =ᵐ[volume.restrict (slab (-A) A B)]
          (fun z => Real.exp (-U z)) ∧
      (fun z => W.density (reflection n z)) =ᵐ[volume.restrict (slab (-A) A B)]
          W.density ∧
      LipschitzOnWith L F (closure (slab (-A) A B)) ∧
      u =ᵐ[volume.restrict (slab (-A) A B)] F ∧
      (∀ H : Space (n + 1) → ℝ,
        ContinuousOn H (closure (slab (-A) A B)) →
        u =ᵐ[volume.restrict (slab (-A) A B)] H →
        EqOn F H (closure (slab (-A) A B))) ∧
      (∀ z ∈ closure (slab (-A) A B), F (reflection n z) = -F z) ∧
      (∀ y ∈ closure B, F (point n (0, y)) = 0) ∧
      (∀ z ∈ domain A B, 0 < F z) ∧
      M = maxOn (closure (slab (-A) A B)) F ∧ 0 < M ∧
      maxOn (closure (slab (-A) A B)) (fun z => |F z|) = M ∧
      maxOn (closure (slab (-A) A B)) (fun z => F z / M) = 1 ∧
      (∀ z ∈ domain A B, 0 < F z / M) ∧
      MemLp u (⊤ : ENNReal) W.measure ∧
      (eLpNorm u (⊤ : ENNReal) W.measure).toReal = M ∧
      HasH1Gradient (slab (-A) A B) (fun z => F z / M)
        (fun z => M⁻¹ • G z) ∧
      (∀ (v : Space (n + 1) → ℝ) (H : Space (n + 1) → Space (n + 1)),
        HasH1Gradient (slab (-A) A B) v H →
        (∫ z in slab (-A) A B, Real.exp (-U z) *
            inner ℝ (M⁻¹ • G z) (H z)) =
          lambda * ∫ z in slab (-A) A B,
            Real.exp (-U z) * (F z / M) * v z) ∧
      Weighted.IsEigenfunction W lambda (fun z => F z / M) ∧
      (IsFirstNeumannEigenfunction (slab (-A) A B) lambda u →
        IsFirstNeumannEigenfunction (slab (-A) A B) lambda (fun z => F z / M)) ∧
      (IsSimpleFirstNeumannEigenfunction (slab (-A) A B) lambda u →
        IsSimpleFirstNeumannEigenfunction (slab (-A) A B) lambda
          (fun z => F z / M)) := by
  have hPC : domain A B ⊆ slab (-A) A B :=
    slab_mono (a := 0) (b := A) (c := -A) (e := A)
      (neg_nonpos.mpr hA.le) le_rfl
  have hC : IsBoundedConvexDomain (slab (-A) A B) :=
    ⟨slab_nonempty (by linarith) hn, slab_open ho, slab_bounded hb, slab_convex hc⟩
  have hP : IsBoundedConvexDomain (domain A B) :=
    ⟨domain_nonempty hA hn, domain_open ho, domain_bounded hb, domain_convex hc⟩
  obtain ⟨F, hFLip, hrep, hunique, _, _, hweights⟩ :=
    Sobolev.bounded_gradient_representative (slab_open ho) (slab_bounded hb)
      (slab_convex hc) (slab_nonempty (by linarith) hn) hu hG
  have huF : HasH1Gradient (slab (-A) A B) F G :=
    hu.congr hrep (Eventually.of_forall fun _ => rfl)
  have hFodd : ∀ z ∈ closure (slab (-A) A B),
      F (reflection n z) = -F z :=
    continuous_odd_on_closure ho hFLip.continuousOn hrep hodd
  have hzeroFace : ∀ y ∈ closure B, F (point n (0, y)) = 0 := by
    intro y hy
    have hz : point n (0, y) ∈ closure (slab (-A) A B) :=
      slab_point_mem_closure (by linarith) ⟨by linarith, hA.le⟩ hy
    have hzodd := hFodd (point n (0, y)) hz
    simp only [reflection_point, neg_zero] at hzodd
    linarith
  have huNonzeroAE :
      ¬u =ᵐ[volume.restrict (slab (-A) A B)] (fun _ => 0) :=
    scalar_ae_ne_zero_of_pair_ne (slab_open ho) hu hunonzero
  have huHalfNonzero : ¬u =ᵐ[volume.restrict (domain A B)] (fun _ => 0) :=
    ae_ne_zero_on_positive_of_odd hA hodd huNonzeroAE
  have hrepP : u =ᵐ[volume.restrict (domain A B)] F :=
    hrep.filter_mono (ae_mono (Measure.restrict_mono hPC le_rfl))
  have hFHalfNonzero : ¬F =ᵐ[volume.restrict (domain A B)] (fun _ => 0) := by
    intro hzero
    exact huHalfNonzero (hrepP.trans hzero)
  have hFnonneg : ∀ᵐ z ∂volume.restrict (domain A B), 0 ≤ F z := by
    filter_upwards [hunonneg, hrepP] with z hz hzu
    rwa [← hzu]
  have heigenF : ∀ (v : Space (n + 1) → ℝ)
      (H : Space (n + 1) → Space (n + 1)),
      HasH1Gradient (slab (-A) A B) v H →
      (∫ z in slab (-A) A B, Real.exp (-U z) * inner ℝ (G z) (H z)) =
        lambda * ∫ z in slab (-A) A B, Real.exp (-U z) * F z * v z := by
    intro v H hv
    calc
      _ = lambda * ∫ z in slab (-A) A B, Real.exp (-U z) * u z * v z :=
        heigen v H hv
      _ = _ := by
        congr 1
        apply integral_congr_ae
        filter_upwards [hrep] with z hz
        rw [← hz]
  have heigenP : ∀ (phi : Space (n + 1) → ℝ), ContDiff ℝ ∞ phi →
      HasCompactSupport phi → tsupport phi ⊆ domain A B →
      (∫ z in domain A B,
          Real.exp (-U z) * inner ℝ (G z) (gradient phi z)) =
        lambda * ∫ z in domain A B, Real.exp (-U z) * F z * phi z := by
    intro phi hphi hsupp hsupport
    have hfull := heigenF phi (gradient phi)
      (hasH1Gradient_test (K := slab (-A) A B) hphi hsupp)
    have hleft :
        (∫ z in slab (-A) A B,
            Real.exp (-U z) * inner ℝ (G z) (gradient phi z)) =
          ∫ z in domain A B,
            Real.exp (-U z) * inner ℝ (G z) (gradient phi z) := by
      apply setIntegral_eq_of_subset_of_forall_sdiff_eq_zero
        (slab_open ho).measurableSet hPC
      intro z hz
      have hnot : z ∉ tsupport phi := fun hzt => hz.2 (hsupport hzt)
      have hgrad : gradient phi z = 0 := by
        simp [gradient, fderiv_of_notMem_tsupport ℝ hnot]
      rw [hgrad, inner_zero_right, mul_zero]
    have hright :
        (∫ z in slab (-A) A B, Real.exp (-U z) * F z * phi z) =
          ∫ z in domain A B, Real.exp (-U z) * F z * phi z := by
      apply setIntegral_eq_of_subset_of_forall_sdiff_eq_zero
        (slab_open ho).measurableSet hPC
      intro z hz
      have hnot : z ∉ tsupport phi := fun hzt => hz.2 (hsupport hzt)
      rw [image_eq_zero_of_notMem_tsupport hnot, mul_zero]
    calc
      _ = ∫ z in slab (-A) A B,
          Real.exp (-U z) * inner ℝ (G z) (gradient phi z) := hleft.symm
      _ = lambda * ∫ z in slab (-A) A B,
          Real.exp (-U z) * F z * phi z := hfull
      _ = _ := congrArg (fun t : ℝ => lambda * t) hright
  have hFpos : ∀ z ∈ domain A B, 0 < F z :=
    continuous_ground_positive (Nat.succ_pos n) hP (hU.mono hPC)
      (huF.restrict hPC)
      (hFLip.continuousOn.mono (hPC.trans subset_closure)) hFnonneg
      hFHalfNonzero hlambda heigenP
  let M : ℝ := maxOn (closure (slab (-A) A B)) F
  have hcompact : IsCompact (closure (slab (-A) A B)) :=
    (slab_bounded hb).isCompact_closure
  have hclosure_ne : (closure (slab (-A) A B)).Nonempty :=
    (slab_nonempty (by linarith) hn).mono subset_closure
  have hMupper : ∀ z ∈ closure (slab (-A) A B), F z ≤ M := by
    intro z hz
    exact (DomainBasics.maxOn_isLUB hcompact hclosure_ne
      hFLip.continuousOn).1 (mem_image_of_mem F hz)
  obtain ⟨a, ha⟩ := domain_nonempty hA hn
  have hMpos : 0 < M :=
    (hFpos a ha).trans_le (hMupper a (subset_closure (hPC ha)))
  have hAbsUpper : ∀ z ∈ closure (slab (-A) A B), |F z| ≤ M := by
    intro z hz
    by_cases hsign : 0 ≤ F z
    · rw [abs_of_nonneg hsign]
      exact hMupper z hz
    · rw [abs_of_neg (lt_of_not_ge hsign)]
      have hrefMem := reflection_maps_closure_symmetric_slab hz
      have hrefBound := hMupper (reflection n z) hrefMem
      rw [hFodd z hz] at hrefBound
      exact hrefBound
  have hMaxAbs : maxOn (closure (slab (-A) A B)) (fun z => |F z|) = M := by
    obtain ⟨zAbs, hzAbs, hzAbsEq⟩ :=
      DomainBasics.maxOn_attained hcompact hclosure_ne hFLip.continuousOn.abs
    obtain ⟨zM, hzM, hzMEq⟩ :=
      DomainBasics.maxOn_attained hcompact hclosure_ne hFLip.continuousOn
    have hzMEq' : F zM = M := by simpa only [M] using hzMEq
    apply le_antisymm
    · rw [← hzAbsEq]
      exact hAbsUpper zAbs hzAbs
    · have hbound := (DomainBasics.maxOn_isLUB hcompact hclosure_ne
          hFLip.continuousOn.abs).1
          (mem_image_of_mem (fun z => |F z|) hzM)
      rw [hzMEq', abs_of_pos hMpos] at hbound
      exact hbound
  have hnormalized :
      maxOn (closure (slab (-A) A B)) (fun z => F z / M) = 1 := by
    have hcont : ContinuousOn (fun z => F z / M)
        (closure (slab (-A) A B)) := hFLip.continuousOn.div_const M
    obtain ⟨zM, hzM, hzmax⟩ :=
      DomainBasics.maxOn_attained hcompact hclosure_ne hcont
    apply le_antisymm
    · rw [← hzmax]
      exact (div_le_one hMpos).mpr (hMupper zM hzM)
    · obtain ⟨q, hq, hqEq⟩ :=
        DomainBasics.maxOn_attained hcompact hclosure_ne hFLip.continuousOn
      have hqEq' : F q = M := by simpa only [M] using hqEq
      have hbound := (DomainBasics.maxOn_isLUB hcompact hclosure_ne hcont).1
        (mem_image_of_mem (fun z => F z / M) hq)
      simpa only [hqEq', div_self hMpos.ne'] using hbound
  have hNormPos : ∀ z ∈ domain A B, 0 < F z / M := by
    intro z hz
    exact div_pos (hFpos z hz) hMpos
  obtain ⟨W, hWdensity⟩ := lipschitz_exponential_weight hC hU
  have hWsym : (fun z => W.density (reflection n z))
      =ᵐ[volume.restrict (slab (-A) A B)] W.density := by
    have href := (reflection_preserving A B).quasiMeasurePreserving.ae_eq hWdensity
    filter_upwards [href, hWdensity] with z hzR hz
    simp only [Function.comp_apply] at hzR
    apply NNReal.coe_injective
    rw [hzR, hUsym, hz]
  obtain ⟨_, hMemW, hMaxW⟩ := hweights W
  have hEss : (eLpNorm u (⊤ : ENNReal) W.measure).toReal = M := by
    calc
      _ = maxOn (closure (slab (-A) A B)) (fun z => ‖F z‖) := hMaxW.symm
      _ = maxOn (closure (slab (-A) A B)) (fun z => |F z|) := by
        simp only [Real.norm_eq_abs]
      _ = M := hMaxAbs
  have hNormPair : HasH1Gradient (slab (-A) A B) (fun z => F z / M)
      (fun z => M⁻¹ • G z) := by
    apply (huF.smul M⁻¹).congr
    · exact Eventually.of_forall fun z => by
        simp only [Pi.smul_apply, smul_eq_mul, div_eq_mul_inv]
        ring
    · exact Eventually.of_forall fun _ => rfl
  have hEigenNorm : ∀ (v : Space (n + 1) → ℝ)
      (H : Space (n + 1) → Space (n + 1)),
      HasH1Gradient (slab (-A) A B) v H →
      (∫ z in slab (-A) A B, Real.exp (-U z) *
          inner ℝ (M⁻¹ • G z) (H z)) =
        lambda * ∫ z in slab (-A) A B,
          Real.exp (-U z) * (F z / M) * v z := by
    intro v H hv
    have hs := weighted_weak_identity_smul
      (D := slab (-A) A B) (w := fun z => Real.exp (-U z))
      (G := G) (u := F) (lambda := lambda)
      (Test := fun v H => HasH1Gradient (slab (-A) A B) v H)
      heigenF M⁻¹ v H hv
    simpa only [Pi.smul_apply, smul_eq_mul, div_eq_mul_inv, mul_comm] using hs
  have hNormNonzeroVol :
      ¬(fun z => F z / M) =ᵐ[volume.restrict (slab (-A) A B)] (fun _ => 0) := by
    intro hzero
    apply huNonzeroAE
    filter_upwards [hrep, hzero] with z hzu hz
    rw [hzu]
    have : F z = 0 := (div_eq_zero_iff).mp hz |>.resolve_right hMpos.ne'
    exact this
  have hNormNonzeroW : ¬(fun z => F z / M) =ᵐ[W.measure] (fun _ => 0) := by
    intro hzero
    exact hNormNonzeroVol (W.ae_iff.mp hzero)
  let q : WeightedSobolev.graph W := WeightedSobolev.ofHasH1Gradient W hNormPair
  have hqrep : WeightedSobolev.scalarMap W q =ᵐ[W.measure]
      (fun z => F z / M) := WeightedSobolev.scalar_ofHasH1Gradient W hNormPair
  have hqne : WeightedSobolev.scalarMap W q ≠ 0 := by
    intro hqzero
    apply hNormNonzeroW
    have hz : WeightedSobolev.scalarMap W q =ᵐ[W.measure] (fun _ => 0) := by
      rw [hqzero]
      exact Lp.coeFn_zero ℝ 2 W.measure
    exact hqrep.symm.trans hz
  have hNormMass : 0 < ∫ z, (F z / M) ^ 2 ∂W.measure := by
    have hsquare : (∫ z, (F z / M) ^ 2 ∂W.measure) =
        ∫ z, (WeightedSobolev.scalarMap W q z) ^ 2 ∂W.measure := by
      apply integral_congr_ae
      filter_upwards [hqrep] with z hz
      rw [hz]
    rw [hsquare]
    exact (WeightedSobolev.scalar_square_pos_iff W _).mpr hqne
  have hEigenW : ∀ (v : Space (n + 1) → ℝ)
      (H : Space (n + 1) → Space (n + 1)),
      HasH1Gradient (slab (-A) A B) v H →
      (∫ z, inner ℝ (M⁻¹ • G z) (H z) ∂W.measure) =
        lambda * ∫ z, (F z / M) * v z ∂W.measure := by
    intro v H hv
    have hleft : (∫ z, inner ℝ (M⁻¹ • G z) (H z) ∂W.measure) =
        ∫ z in slab (-A) A B,
          Real.exp (-U z) * inner ℝ (M⁻¹ • G z) (H z) := by
      rw [W.integral_density]
      apply integral_congr_ae
      filter_upwards [hWdensity] with z hz
      rw [hz]
      simp only [smul_eq_mul]
    have hright : (∫ z, (F z / M) * v z ∂W.measure) =
        ∫ z in slab (-A) A B,
          Real.exp (-U z) * (F z / M) * v z := by
      rw [W.integral_density]
      apply integral_congr_ae
      filter_upwards [hWdensity] with z hz
      rw [hz]
      simp only [smul_eq_mul]
      ring
    rw [hleft, hright]
    exact hEigenNorm v H hv
  have hActualNorm : Weighted.IsEigenfunction W lambda (fun z => F z / M) :=
    ⟨hNormMass, fun z => M⁻¹ • G z, hNormPair, hEigenW⟩
  exact ⟨F, M, W, hWdensity, hWsym, hFLip, hrep, hunique, hFodd, hzeroFace,
    hFpos, rfl, hMpos, hMaxAbs, hnormalized, hNormPos, hMemW, hEss,
    hNormPair, hEigenNorm, hActualNorm,
    fun hfirst => isFirstNeumannEigenfunction_div_ae hMpos.ne' hrep hfirst,
    fun hsimple => isSimpleFirstNeumannEigenfunction_div_ae hMpos.ne' hrep hsimple⟩

end Cylinder
end HotSpots
