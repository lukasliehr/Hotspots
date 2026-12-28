import HotSpots.Barrel.HeatLift.ActualBarrelHeatResidual
import HotSpots.Barrel.HeatLift.PolynomialBarrelHeatGeometry

/-! Complete discharge of the heat residual on the actual selected
polynomial barrel, including its normalized outer trace. -/
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 1000000
open MeasureTheory Set Filter
open scoped Topology NNReal ENNReal

namespace HotSpots.Barrel.PolynomialBase
open WeightedSobolev
variable {k p : ℕ} [NeZero p] {D : Set (Space k)} (B : PolynomialBase D)
  [CompactSpace (closure D)] [IsFiniteMeasure (volume.restrict D)]
  {T : ℝ} (hT : 0 < T) (hp : 0 < p) (hMp : 2 * B.M < (p : ℝ))
local notation "K" => Barrel.domain p D (radius p T B.potential)
local notation "VB" => B.barrelWeight hT p hp hMp
local notation "Tr" => B.heatOuterTrace hT p hp hMp
local notation "H" => OrdinaryNeumann.lift B.dimension B.domain p

theorem heat_residual (lam : ℝ) {eps : ℝ} (heps : 0 < eps) (phi : C(closure D,ℝ)) :
    ∃ hH : HasH1Gradient K (H lam eps T phi) (gradient (H lam eps T phi)),
      (∃ M : ℝ≥0, LipschitzOnWith M (H lam eps T phi) (closure K)) ∧
      (Tr (ofHasH1Gradient VB hH) =ᵐ[rayParameterMeasure p D (radius p T B.potential)
          (B.barrelDensity hT p hp hMp).ennDensity]
        fun y => H lam eps T phi ((coordinates k p).symm
          (y.1,radius p T B.potential y.1 • (y.2 : Space p)))) ∧
      ∀ (lamp : ℝ) (q : Space (k+p) → ℝ) (Q : Space (k+p) → Space (k+p))
        (hq : HasH1Gradient K q Q), Tr (ofHasH1Gradient VB hq) = 0 →
        (∫ z in K, inner ℝ (gradient (H lam eps T phi) z) (Q z)) -
          lamp * (∫ z in K, H lam eps T phi z * q z) =
          ∫ z in K, ((lam-lamp) * H lam eps T phi z -
            OrdinaryNeumann.correction B.dimension B.domain p lam eps T phi z) * q z := by
  letI : IsProbabilityMeasure (weightedVolume p D (radius p T B.potential)
      (B.barrelDensity hT p hp hMp).ennDensity) := B.barrel_probability hT p hp hMp
  have hm : (0 : ℝ) < Real.sqrt (2*T*p)/2 := by positivity
  exact OrdinaryNeumann.actual_barrel_heat_residual B.dimension B.domain hp T hT
    (B.barrelDensity hT p hp hMp) (radius_concave B.convex p T) (B.radius_positive hT p hp hMp)
    (m := ⟨Real.sqrt (2*T*p)/2,hm.le⟩) hm (B.radius_closure_lipschitz hT p hp)
    (B.radius_closure_lower hT p hp hMp) (fun x hx => radius_le_scale p T (B.bounds x hx).1)
    lam heps phi

/-- Probability-normalized form of `heat_residual`, ready for the actual
mixed comparison on `B.barrelWeight`. -/
theorem heat_residual_normalized (lam : ℝ) {eps : ℝ} (heps : 0 < eps)
    (phi : C(closure D, ℝ)) :
    ∃ hH : HasH1Gradient K (H lam eps T phi) (gradient (H lam eps T phi)),
      (∃ M : ℝ≥0, LipschitzOnWith M (H lam eps T phi) (closure K)) ∧
      (Tr (ofHasH1Gradient VB hH) =ᵐ[rayParameterMeasure p D
          (radius p T B.potential) (B.barrelDensity hT p hp hMp).ennDensity]
        fun y => H lam eps T phi ((coordinates k p).symm
          (y.1, radius p T B.potential y.1 • (y.2 : Space p)))) ∧
      ∀ (lamp : ℝ) (v : graph VB), Tr v = 0 →
        energy VB (ofHasH1Gradient VB hH) v -
          lamp * inner ℝ (scalarMap VB (ofHasH1Gradient VB hH))
            (scalarMap VB v) =
        ∫ z, ((lam - lamp) * H lam eps T phi z -
          OrdinaryNeumann.correction B.dimension B.domain p lam eps T phi z) *
            scalarMap VB v z ∂(VB).measure := by
  obtain ⟨hH, hLip, htrace, hraw⟩ := B.heat_residual hT hp hMp lam heps phi
  refine ⟨hH, hLip, htrace, ?_⟩
  intro lamp v hv
  have hvEq : ofHasH1Gradient VB (hasH1Gradient VB v) = v := by
    exact scalarMap_injective VB (Barrel.domain_open p B.domain.2.1
      (radius_continuousOn p T B.continuous))
      (Lp.ext (scalar_ofHasH1Gradient VB (hasH1Gradient VB v)))
  have hr := hraw lamp (scalarMap VB v) (gradientMap VB v)
    (hasH1Gradient VB v) (by simpa only [hvEq] using hv)
  rw [energy_integral, scalar_inner_integral]
  have hgrad := gradient_ofHasH1Gradient VB hH
  have hscalar := scalar_ofHasH1Gradient VB hH
  rw [integral_congr_ae (hgrad.mono fun _ h =>
      congrArg (fun q => inner ℝ q (gradientMap VB v _)) h),
    integral_congr_ae (hscalar.mono fun _ h =>
      congrArg (fun q => q * scalarMap VB v _) h)]
  let fg : Space (k + p) → ℝ := fun z =>
    inner ℝ (gradient (H lam eps T phi) z) (gradientMap VB v z)
  let fs : Space (k + p) → ℝ := fun z =>
    H lam eps T phi z * scalarMap VB v z
  let fr : Space (k + p) → ℝ := fun z =>
    ((lam - lamp) * H lam eps T phi z -
      OrdinaryNeumann.correction B.dimension B.domain p lam eps T phi z) *
        scalarMap VB v z
  change (∫ z, fg z ∂(VB).measure) - lamp * (∫ z, fs z ∂(VB).measure) =
    ∫ z, fr z ∂(VB).measure
  have hscale (f : Space (k + p) → ℝ) :
      (∫ z, f z ∂(VB).measure) =
        (volume (Barrel.domain p D (radius p T B.potential)))⁻¹.toReal *
          ∫ z in Barrel.domain p D (radius p T B.potential), f z := by
    let μ : Measure (Space (k + p)) :=
      (volume (Barrel.domain p D (radius p T B.potential)))⁻¹ •
        volume.restrict (Barrel.domain p D (radius p T B.potential))
    have hm : (VB).measure = μ := by
      exact (B.barrelWeight_measure hT p hp hMp).trans rfl
    change (∫ z, f z ∂(VB).measure) = _
    rw [hm, show μ =
      (volume (Barrel.domain p D (radius p T B.potential)))⁻¹ •
        volume.restrict (Barrel.domain p D (radius p T B.potential)) from rfl,
      integral_smul_measure]
    rfl
  rw [hscale fg, hscale fs, hscale fr]
  change (∫ z in K, fg z) - lamp * (∫ z in K, fs z) = ∫ z in K, fr z at hr
  let c : ℝ :=
    (volume (Barrel.domain p D (radius p T B.potential)))⁻¹.toReal
  change c * (∫ z in K, fg z) - lamp * (c * ∫ z in K, fs z) =
    c * ∫ z in K, fr z
  calc
    c * (∫ z in K, fg z) - lamp * (c * ∫ z in K, fs z) =
        c * ((∫ z in K, fg z) - lamp * ∫ z in K, fs z) := by ring
    _ = c * ∫ z in K, fr z := congrArg (fun q => c * q) hr

end HotSpots.Barrel.PolynomialBase
