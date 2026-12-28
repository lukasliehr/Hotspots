import HotSpots.Sobolev.Calculus.WeightedLocalGreen
import HotSpots.Sobolev.Approximation.CompactInteriorWeightedApproximation
import HotSpots.Sobolev.Calculus.WeakTruncation
import HotSpots.Sobolev.WeakGradient.ZeroGradient
import HotSpots.Core.SpectralGap.RealDensityWeight
import HotSpots.Regularity.SmoothHeat.ClassicalH1Gradient

/-! Local comparison with the explicit exponential barrier.  The smooth
supersolution inequality is first closed in the actual weighted graph, and
then tested with the exact positive part of the barrier difference. -/

noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 800000
open MeasureTheory Set Metric Filter Laplacian InnerProductSpace
open scoped Topology ContDiff NNReal

namespace HotSpots
open WeightedSobolev ClassicalPDE

variable {d : ℕ} {D F : Set (Space d)} {U u h w f : Space d → ℝ}
  {G H : Space d → Space d} {K : ℝ≥0}

/-- The exponential of a Lipschitz potential on a bounded convex domain is
an actual bounded positive weight, with the requested density a.e. -/
theorem lipschitz_exponential_weight
    (hD : IsBoundedConvexDomain D) (hU : LipschitzOnWith K U D) :
    ∃ W : Weight D,
      (fun x => (W.density x : ℝ)) =ᵐ[volume.restrict D]
        (fun x => Real.exp (-U x)) := by
  obtain ⟨g, hg, he⟩ := hU.extend_real
  obtain ⟨C, hC⟩ :=
    (hD.2.2.1.isCompact_closure.image hg.continuous).isBounded.exists_norm_le
  let B : ℝ := max C 0
  have hUB (x : Space d) (hx : x ∈ D) : ‖U x‖ ≤ B := by
    rw [he hx]
    exact (hC _ (mem_image_of_mem g (subset_closure hx))).trans (le_max_left C 0)
  have hlo (x : Space d) (hx : x ∈ D) : Real.exp (-B) ≤ Real.exp (-U x) := by
    apply Real.exp_le_exp.mpr
    have huB : U x ≤ B := (le_abs_self (U x)).trans (by simpa [Real.norm_eq_abs] using hUB x hx)
    linarith
  have hhi (x : Space d) (hx : x ∈ D) : Real.exp (-U x) ≤ Real.exp B := by
    apply Real.exp_le_exp.mpr
    have hneg : -U x ≤ ‖U x‖ := by rw [Real.norm_eq_abs]; exact neg_le_abs _
    exact hneg.trans (hUB x hx)
  have hexp : ContinuousOn (fun x => Real.exp (-U x)) D :=
    Real.continuous_exp.comp_continuousOn hU.continuousOn.neg
  let W : Weight D := continuousDensityWeight hD.2.1.measurableSet
    (fun x => Real.exp (-U x)) hexp
    (Real.exp_pos (-B)) hlo hhi
  refine ⟨W, ?_⟩
  exact continuousDensityWeight_density hD.2.1.measurableSet
    (fun x => Real.exp (-U x)) hexp
    (Real.exp_pos (-B)) hlo hhi

theorem weighted_energy_eq_raw
    (W : Weight D)
    (hw : (fun x => (W.density x : ℝ)) =ᵐ[volume.restrict D] w)
    {A B : Space d → Space d}
    (hf : HasH1Gradient D f A) (hh : HasH1Gradient D h B) :
    energy W (ofHasH1Gradient W hf) (ofHasH1Gradient W hh) =
      ∫ x in D, w x * inner ℝ (A x) (B x) := by
  rw [energy_density]
  apply integral_congr_ae
  filter_upwards [hw, W.ae_iff.mp (gradient_ofHasH1Gradient W hf),
    W.ae_iff.mp (gradient_ofHasH1Gradient W hh)] with x hx hA hB
  rw [hx, hA, hB]

theorem ofHasH1Gradient_sub_eq
    (hD : IsOpen D) (W : Weight D)
    {f h : Space d → ℝ} {F H : Space d → Space d}
    (hf : HasH1Gradient D f F) (hh : HasH1Gradient D h H) :
    ofHasH1Gradient W (hf.sub hh) =
      ofHasH1Gradient W hf - ofHasH1Gradient W hh := by
  apply scalarMap_injective W hD
  apply Lp.ext
  rw [map_sub]
  filter_upwards [scalar_ofHasH1Gradient W (hf.sub hh),
    scalar_ofHasH1Gradient W hf, scalar_ofHasH1Gradient W hh,
    Lp.coeFn_sub (scalarMap W (ofHasH1Gradient W hf))
      (scalarMap W (ofHasH1Gradient W hh))] with x hsub hf' hh' hrhs
  calc
    _ = (f - h) x := hsub
    _ = f x - h x := rfl
    _ = (scalarMap W (ofHasH1Gradient W hf) : Space d → ℝ) x -
        (scalarMap W (ofHasH1Gradient W hh) : Space d → ℝ) x := by
      rw [hf', hh']
    _ = ((scalarMap W (ofHasH1Gradient W hf) : Space d → ℝ) -
        (scalarMap W (ofHasH1Gradient W hh) : Space d → ℝ)) x := rfl
    _ = _ := hrhs.symm

/-- A supersolution inequality stated only for nonnegative ambient smooth
compact tests extends to every nonnegative actual weak pair whose scalar
component vanishes off a compact subset of the domain. -/
theorem smooth_supersolution_compact_test
    (hD : IsBoundedConvexDomain D) (W : Weight D)
    (hw : (fun x => (W.density x : ℝ)) =ᵐ[volume.restrict D] w)
    (hu : HasH1Gradient D u G)
    (hsuper : ∀ (phi : Space d → ℝ), ContDiff ℝ ∞ phi →
      HasCompactSupport phi → tsupport phi ⊆ D →
      (∀ x, 0 ≤ phi x) →
      0 ≤ ∫ x in D, w x * inner ℝ (G x) (gradient phi x))
    (hF : IsCompact F) (hFD : F ⊆ D) (hh : HasH1Gradient D h H)
    (hz : ∀ᵐ x ∂volume.restrict D, x ∉ F → h x = 0)
    (hnonneg : ∀ᵐ x ∂volume.restrict D, 0 ≤ h x) :
    0 ≤ energy W (ofHasH1Gradient W hu) (ofHasH1Gradient W hh) := by
  obtain ⟨_, phi, hphi, hs, _, _, ht, hp⟩ :=
    Mollification.compact_interior_weighted_approximation
      hD.2.1 hD.2.2.1 hF hFD hh hz
  have hseq (n : ℕ) :
      0 ≤ energy W (ofHasH1Gradient W hu) (ofHasH1Gradient W (hphi n)) := by
    rw [weighted_energy_eq_raw W hw hu (hphi n)]
    exact hsuper (phi n) (hs n).1 (hs n).2.1 (hs n).2.2 (hp hnonneg n)
  have hgradlim : Tendsto
      (fun n => gradientMap W (ofHasH1Gradient W (hphi n))) atTop
      (nhds (gradientMap W (ofHasH1Gradient W hh))) :=
    ((gradientMap W).continuous.tendsto (ofHasH1Gradient W hh)).comp (ht W)
  have hlim : Tendsto
      (fun n => energy W (ofHasH1Gradient W hu) (ofHasH1Gradient W (hphi n)))
      atTop (nhds (energy W (ofHasH1Gradient W hu) (ofHasH1Gradient W hh))) := by
    simpa only [energy] using
      Tendsto.inner (𝕜 := ℝ) tendsto_const_nhds hgradlim
  exact le_of_tendsto_of_tendsto tendsto_const_nhds hlim
    (Eventually.of_forall hseq)

/-- Positivity on one closed ball propagates through the larger barrier ball
for an actual continuous weak supersolution. -/
theorem positive_ball_propagation
    (hd : 0 < d) (hD : IsBoundedConvexDomain D)
    (hU : LipschitzOnWith K U D)
    (hu : HasH1Gradient D u G) (hucont : ContinuousOn u D)
    (hunonneg : ∀ x ∈ D, 0 ≤ u x)
    (hsuper : ∀ (phi : Space d → ℝ), ContDiff ℝ ∞ phi →
      HasCompactSupport phi → tsupport phi ⊆ D →
      (∀ x, 0 ≤ phi x) →
      0 ≤ ∫ x in D, Real.exp (-U x) * inner ℝ (G x) (gradient phi x))
    {a : Space d} {r R delta : ℝ} (hr : 0 < r) (hrR : r < R)
    (hdelta : 0 < delta) (hball : closedBall a R ⊆ D)
    (hinner : ∀ x ∈ closedBall a r, delta ≤ u x) :
    let k := ballBarrierRate d K r R
    let psi := exponentialBallBarrier a R k delta
    (∀ x ∈ D, psi x ≤ u x) ∧ (∀ x ∈ ball a R, 0 < u x) := by
  dsimp only
  let k := ballBarrierRate d K r R
  let psi := exponentialBallBarrier a R k delta
  let h : Space d → ℝ := fun x => max (psi x - u x) 0
  let H : Space d → Space d := fun x =>
    if 0 < psi x - u x then gradient psi x - G x else 0
  have hgradbound : ∀ᵐ x ∂volume.restrict D, ‖gradient U x‖ ≤ (K : ℝ) := by
    filter_upwards [ae_restrict_mem hD.2.1.measurableSet] with x hx
    exact LipschitzAnalysis.norm_gradient_le_on hD.2.1 hU hx
  obtain ⟨hk, hpsis, happly, hpsilt, hpsipos, hpsiout, hdrift⟩ :=
    exponential_ball_barrier (b := gradient U) hd hr hrR hdelta hball hgradbound
  have hpsi : HasH1Gradient D psi (gradient psi) :=
    bounded_contDiff_hasH1Gradient hD.2.1 hD.2.2.1
      (hpsis.of_le (by simp))
  have hdiff : HasH1Gradient D (fun x => psi x - u x)
      (fun x => gradient psi x - G x) := hpsi.sub hu
  have hh : HasH1Gradient D h H := by
    simpa only [h, H] using
      hdiff.positive_part hD.2.1 hD.2.2.1 hD.2.2.2 hD.1
  have hz : ∀ᵐ x ∂volume.restrict D, x ∉ closedBall a R → h x = 0 := by
    filter_upwards [ae_restrict_mem hD.2.1.measurableSet] with x hxD
    intro hx
    have hout : x ∉ ball a R := fun hxb => hx (ball_subset_closedBall hxb)
    change max (psi x - u x) 0 = 0
    rw [max_eq_right]
    exact sub_nonpos.mpr ((hpsiout x hout).trans (hunonneg x hxD))
  have hhnonneg : ∀ᵐ x ∂volume.restrict D, 0 ≤ h x :=
    Eventually.of_forall fun x => le_max_right _ _
  obtain ⟨W, hW⟩ := lipschitz_exponential_weight hD hU
  let vu : graph W := ofHasH1Gradient W hu
  let vp : graph W := ofHasH1Gradient W hpsi
  let vh : graph W := ofHasH1Gradient W hh
  have htest : 0 ≤ energy W vu vh := by
    exact smooth_supersolution_compact_test hD W hW hu hsuper
      (isCompact_closedBall a R) hball hh hz hhnonneg
  have hgreen : energy W vp vh =
      ∫ x in D, Real.exp (-U x) *
        (-(Δ psi) x + inner ℝ (gradient U x) (gradient psi x)) * h x := by
    dsimp only [vp, vh]
    exact (weighted_energy_eq_raw W hW hpsi hh).trans
      (compact_weighted_green (D := D) (w := fun x => Real.exp (-U x))
        (b := gradient U) (psi := psi) (F := closedBall a R) (h := h) (H := H)
        hD (lipschitz_exp_neg_hasH1Gradient hD hU)
        (hpsis.of_le (by decide)) (isCompact_closedBall a R) hball hh hz)
  have hrhs : (∫ x in D, Real.exp (-U x) *
      (-(Δ psi) x + inner ℝ (gradient U x) (gradient psi x)) * h x) ≤ 0 := by
    apply integral_nonpos_of_ae
    filter_upwards [hdrift, ae_restrict_mem hD.2.1.measurableSet] with x hxdrift hxD
    by_cases hhx : h x = 0
    · simp [hhx]
    · have hhpos : 0 < h x := lt_of_le_of_ne (le_max_right _ _) (Ne.symm hhx)
      have hdu : 0 < psi x - u x := by
        by_contra hn
        change 0 < max (psi x - u x) 0 at hhpos
        rw [max_eq_right (le_of_not_gt hn)] at hhpos
        exact (lt_irrefl 0) hhpos
      have hlower : r ≤ ‖x - a‖ := by
        by_contra hn
        have hnorm : ‖x - a‖ ≤ r := (lt_of_not_ge hn).le
        have hxr : x ∈ closedBall a r := by
          simpa only [mem_closedBall, dist_eq_norm] using hnorm
        linarith [hpsilt x, hinner x hxr]
      have hupper : ‖x - a‖ ≤ R := by
        by_contra hn
        have hnorm : R ≤ ‖x - a‖ := (lt_of_not_ge hn).le
        have hxout : x ∉ ball a R := by
          simpa only [mem_ball, dist_eq_norm, not_lt] using hnorm
        linarith [hpsiout x hxout, hunonneg x hxD]
      have hL : -(Δ psi) x + inner ℝ (gradient U x) (gradient psi x) ≤ 0 := by
        have hb := hxdrift hlower hupper
        simpa only [psi, k] using hb.1.trans hb.2.le
      exact mul_nonpos_of_nonpos_of_nonneg
        (mul_nonpos_of_nonneg_of_nonpos (Real.exp_pos _).le hL) hhpos.le
  have hselfdiff : energy W vh vh =
      energy W (ofHasH1Gradient W hdiff) vh := by
    rw [weighted_energy_eq_raw W hW hh hh,
      weighted_energy_eq_raw W hW hdiff hh]
    apply integral_congr_ae
    exact Eventually.of_forall fun x => by
      by_cases hx : 0 < psi x - u x
      · simp only [H, if_pos hx]
      · simp only [H, if_neg hx, inner_zero_right]
  have hsub : ofHasH1Gradient W hdiff = vp - vu := by
    simpa only [vp, vu] using ofHasH1Gradient_sub_eq hD.2.1 W hpsi hu
  have henergy_nonpos : energy W vh vh ≤ 0 := by
    rw [hselfdiff, hsub]
    calc
      energy W (vp - vu) vh = energy W vp vh - energy W vu vh := by
        simp only [energy, map_sub, inner_sub_left]
      _ ≤ 0 := by rw [hgreen]; linarith
  have henergy_zero : energy W vh vh = 0 :=
    le_antisymm henergy_nonpos (energy_nonneg W vh)
  let : IsFiniteMeasure (volume.restrict D) :=
    ⟨by simpa using hD.2.2.1.measure_lt_top (μ := volume)⟩
  obtain ⟨c, hc⟩ :=
    (energy_eq_zero_iff_constant W hD.2.1 hD.2.2.2.isPreconnected vh).mp henergy_zero
  have hvhraw : scalarMap W vh =ᵐ[W.measure] h := by
    dsimp only [vh]
    exact scalar_ofHasH1Gradient W hh
  have hrawc : h =ᵐ[volume.restrict D] (fun _ => c) :=
    by
    filter_upwards [W.ae_iff.mp hvhraw, W.ae_iff.mp hc] with x hx hc'
    exact hx.symm.trans hc'
  have hhcont : ContinuousOn h D := by
    intro x hx
    have hpsiAt : ContinuousAt psi x := hpsis.continuous.continuousAt
    have huAt : ContinuousAt u x := (hucont x hx).continuousAt (hD.2.1.mem_nhds hx)
    exact ContinuousAt.continuousWithinAt
      ((hpsiAt.sub huAt).max
        (continuousAt_const : ContinuousAt (fun _ : Space d => (0 : ℝ)) x))
  have hpoint : EqOn h (fun _ => c) D :=
    Measure.eqOn_open_of_ae_eq hrawc hD.2.1 hhcont continuousOn_const
  have hR : 0 < R := hr.trans hrR
  have haR : a ∈ closedBall a R := mem_closedBall_self hR.le
  have har : a ∈ closedBall a r := mem_closedBall_self hr.le
  have haD : a ∈ D := hball haR
  have ha0 : h a = 0 := by
    change max (psi a - u a) 0 = 0
    rw [max_eq_right]
    exact sub_nonpos.mpr ((hpsilt a).le.trans (hinner a har))
  have hc0 : c = 0 := (hpoint haD).symm.trans ha0
  have hcompare : ∀ x ∈ D, psi x ≤ u x := by
    intro x hxD
    have hx0 : h x = 0 := (hpoint hxD).trans hc0
    have hle := le_max_left (psi x - u x) 0
    change psi x - u x ≤ h x at hle
    rw [hx0] at hle
    linarith
  exact ⟨hcompare, fun x hx =>
    (hpsipos x hx).trans_le (hcompare x (hball (ball_subset_closedBall hx)))⟩

end HotSpots
