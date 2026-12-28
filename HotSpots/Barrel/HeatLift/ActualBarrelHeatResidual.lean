import HotSpots.Barrel.HeatLift.OrdinaryNeumannHeatLift
import HotSpots.Barrel.HeatLift.BarrelHeatResidualTransfer
import HotSpots.Barrel.Angular.BarrelRadiusConvex

/-! The ordinary Neumann heat lift is an actual full weak pair on the
original barrel. Its actual outer trace is its continuous restriction,
and every actual outer-zero test satisfies the exact residual identity. -/
noncomputable section
set_option autoImplicit false
open MeasureTheory Set Metric Filter
open scoped Topology NNReal ENNReal

namespace HotSpots.OrdinaryNeumann
open WeightedSobolev Barrel ProductCylinder
variable {d p : ℕ} [NeZero p] {D : Set (Space d)} (hd : 0 < d)
  (hD : IsBoundedConvexDomain D) [CompactSpace (closure D)]
  [IsFiniteMeasure (volume.restrict D)] (hp : 0 < p) (T : ℝ) (hT : 0 < T)
  (WB : BaseWeight D) {R : Space d → ℝ}
  (hconc : ConcaveOn ℝ (closure D) R) (hpositive : ∀ x ∈ closure D, 0 < R x)
  [IsProbabilityMeasure (weightedVolume p D R WB.ennDensity)]
  {LR m : ℝ≥0} (hm : 0 < m) (hR : LipschitzOnWith LR R (closure D))
  (hlower : ∀ x ∈ closure D, (m : ℝ) ≤ R x)
  (hupper : ∀ x ∈ closure D, R x ≤ Real.sqrt (2*T*p))
local notation "C0" => (Subtype.mk (Real.sqrt (2*T*p)) (Real.sqrt_nonneg _) : ℝ≥0)
local notation "VB" => WB.onBarrel p (And.left (And.right hD)) hR.continuousOn
local notation "Tr" => outerTrace hp WB (And.left (And.right hD)) hR.continuousOn hD hconc hpositive
  (C := C0) (fun x hx => hupper x (subset_closure hx))
local notation "K" => Barrel.domain p D R
local notation "H" => lift hd hD p

include hT hm hlower in
theorem actual_barrel_heat_residual (lam : ℝ) {eps : ℝ} (heps : 0 < eps)
    (phi : C(closure D,ℝ)) :
    ∃ hH : HasH1Gradient K (H lam eps T phi) (gradient (H lam eps T phi)),
      (∃ M : ℝ≥0, LipschitzOnWith M (H lam eps T phi) (closure K)) ∧
      (Tr (ofHasH1Gradient VB hH) =ᵐ[rayParameterMeasure p D R WB.ennDensity]
        fun y => H lam eps T phi ((coordinates d p).symm (y.1,R y.1 • (y.2 : Space p)))) ∧
      ∀ (lamp : ℝ) (q : Space (d+p) → ℝ) (Q : Space (d+p) → Space (d+p))
        (hq : HasH1Gradient K q Q), Tr (ofHasH1Gradient VB hq) = 0 →
        (∫ z in K, inner ℝ (gradient (H lam eps T phi) z) (Q z)) -
          lamp * (∫ z in K, H lam eps T phi z * q z) =
          ∫ z in K, ((lam-lamp) * H lam eps T phi z - correction hd hD p lam eps T phi z) * q z := by
  obtain ⟨r,hr,hmap,hJ,M,hM⟩ := cylinder_exists hd hD hp lam heps hT phi
  have hsub := domain_subset_productCylinder (p := p)
    (fun x hx => hupper x (subset_closure hx)) hr.le
  have hH := hJ.restrict hsub
  have hLip := hM.mono (closure_subset_productCylinder hR.continuousOn hpositive hupper hr.le)
  refine ⟨hH,⟨M,hLip⟩,?_,?_⟩
  · exact outerTrace_of_continuous_rep hp WB hD.2.1 hR.continuousOn hD hconc hpositive (C := C0)
      (fun x hx => hupper x (subset_closure hx)) (ofHasH1Gradient VB hH) hLip.continuousOn
      (scalar_ofHasH1Gradient VB hH)
  · intro lamp q Q hq hz
    have hpos : ∀ t ∈ Icc (-eps/2) T, 0 < t+eps := by intro t ht; linarith [ht.1]
    exact barrel_regularized_weak_residual (weight D) hd hD.2.1 hD.2.2.1 hD.2.2.2 hD.1
      (zero_lipschitz D) (convexOn_const (0 : ℝ) hD.2.2.2) (zero_density D)
      WB hconc hpositive hm hR hlower (C := C0) hupper (BoundedWeight.one_measure _) hp lam lamp eps T
      (closureInput (weight D) hD.2.1 hD.2.2.1 phi) (show C0 < r from hr)
      isCompact_Icc (convex_Icc _ _) hpos hmap hJ hq hz

include hT hp hR hpositive hupper in
theorem actual_barrel_heat_residual_bound (lam : ℝ) {eps : ℝ} (heps : 0 < eps)
    (phi : C(closure D,ℝ)) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ (lamp : ℝ) (z : Space (d+p)), z ∈ closure K →
      ‖(lam-lamp) * H lam eps T phi z - correction hd hD p lam eps T phi z‖ ≤
        C * (|lamp-lam| + (p : ℝ)⁻¹) := by
  obtain ⟨C,hC,hbound⟩ := residual_uniform_bound hd hD lam heps hT phi
  refine ⟨C,hC,?_⟩
  intro lamp z hz
  rw [Barrel.domain_closure p hR.continuousOn hpositive] at hz
  apply hbound p hp lamp z hz.1
  have hnorm : ‖fiberMap d p z‖ ≤ Real.sqrt (2*T*p) := hz.2.trans (hupper _ hz.1)
  have hs := pow_le_pow_left₀ (norm_nonneg _) hnorm 2
  rwa [Real.sq_sqrt (by positivity : 0 ≤ 2*T*p)] at hs

end HotSpots.OrdinaryNeumann
