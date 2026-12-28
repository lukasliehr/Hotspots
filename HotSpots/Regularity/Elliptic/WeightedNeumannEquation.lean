import HotSpots.Regularity.Elliptic.ChartNeumannTransport
import HotSpots.Spectrum.Forms.WeightedEigenfunctionBridge
import HotSpots.Sobolev.Cylinder.WeightedGraphIdentities
import HotSpots.Barrel.OuterTrace.RelativeSupportExtension

/-! The actual weighted form identity implies the literal full Neumann
identity against every original H1 test, using the exact density relation. -/
noncomputable section
set_option autoImplicit false
open MeasureTheory Set Filter

namespace HotSpots
variable {d : ℕ} {D : Set (Space d)}

theorem NeumannEquation.congr {w F H : Space d → ℝ} {Du G : Space d → Space d}
    (h : NeumannEquation D w Du F) (hDu : Du =ᵐ[volume.restrict D] G)
    (hF : F =ᵐ[volume.restrict D] H) : NeumannEquation D w G H := by
  intro φ Dφ hφ
  calc
    _ = ∫ x in D, inner ℝ (w x • Du x) (Dφ x) := by
      apply integral_congr_ae
      filter_upwards [hDu] with x hx
      rw [hx]
    _ = ∫ x in D, (w x * F x) * φ x := h φ Dφ hφ
    _ = _ := by
      apply integral_congr_ae
      filter_upwards [hF] with x hx
      rw [hx]

/-- A full Neumann equation may be tested by an H1 pair supported compactly
inside a smaller open region.  The test is extended by zero across the
artificial interface, while the two integrals reduce back to that region. -/
theorem NeumannEquation.local_compact_test
    {U O Ω K : Set (Space d)} {w F φ : Space d → ℝ}
    {Du Dφ : Space d → Space d}
    (heq : NeumannEquation U w Du F)
    (hO : IsOpen O) (hOU : O ⊆ U)
    (hΩ : IsOpen Ω) (hbΩ : Bornology.IsBounded Ω)
    (hcover : U ∩ Ω ⊆ O) (hK : IsCompact K) (hKΩ : K ⊆ Ω)
    (hφ : HasH1Gradient O φ Dφ)
    (hz : ∀ᵐ x ∂volume.restrict O, x ∉ K → φ x = 0) :
    (∫ x in O, inner ℝ (w x • Du x) (Dφ x)) =
      ∫ x in O, (w x * F x) * φ x := by
  have htest : HasH1Gradient U (O.indicator φ) (O.indicator Dφ) :=
    hφ.extend_of_scalar_support hO hOU hΩ hbΩ hcover hK hKΩ hz
  have hfull := heq (O.indicator φ) (O.indicator Dφ) htest
  have hOm : MeasurableSet O := hO.measurableSet
  have hleft :
      (∫ x in U, inner ℝ (w x • Du x) (O.indicator Dφ x)) =
        ∫ x in O, inner ℝ (w x • Du x) (Dφ x) := by
    calc
      _ = ∫ x in U, O.indicator
          (fun y => inner ℝ (w y • Du y) (Dφ y)) x := by
        apply integral_congr_ae
        exact Eventually.of_forall fun x => by
          by_cases hx : x ∈ O <;> simp [hx]
      _ = _ := by rw [integral_indicator hOm,
        Measure.restrict_restrict_of_subset hOU]
  have hright :
      (∫ x in U, (w x * F x) * O.indicator φ x) =
        ∫ x in O, (w x * F x) * φ x := by
    calc
      _ = ∫ x in U, O.indicator (fun y => (w y * F y) * φ y) x := by
        apply integral_congr_ae
        exact Eventually.of_forall fun x => by
          by_cases hx : x ∈ O <;> simp [hx]
      _ = _ := by rw [integral_indicator hOm,
        Measure.restrict_restrict_of_subset hOU]
  rwa [hleft, hright] at hfull

namespace WeightedSobolev
variable (W : Weight D) {w : Space d → ℝ}

theorem form_equation_neumann (hdensity : (fun x => (W.density x : ℝ)) =ᵐ[volume.restrict D] w)
    (u : graph W) (F : ScalarL2 W)
    (heq : ∀ v : graph W, energy W u v = inner ℝ F (scalarMap W v)) :
    NeumannEquation D w (Sobolev.gradientMap D (toBaseGraph W u)) (W.toBase ℝ F) := by
  intro φ Dφ hφ
  let v := ofHasH1Gradient W hφ
  have hv : scalarMap W v =ᵐ[volume.restrict D] φ := W.ae_iff.mp (scalar_ofHasH1Gradient W hφ)
  have hDv : gradientMap W v =ᵐ[volume.restrict D] Dφ := W.ae_iff.mp (gradient_ofHasH1Gradient W hφ)
  have hDu := W.ae_iff.mp (gradient_toBaseGraph_ae W u)
  calc
    _ = energy W u v := by
      rw [energy_density]
      apply integral_congr_ae
      filter_upwards [hdensity, hDu, hDv] with x hw hu hv
      rw [hw, hu, hv, real_inner_smul_left]
    _ = inner ℝ F (scalarMap W v) := heq v
    _ = _ := by
      rw [scalar_inner_integral, W.integral_density]
      apply integral_congr_ae
      filter_upwards [hdensity, W.toBase_ae ℝ F, hv] with x hw hF hφ
      simp only [smul_eq_mul]
      rw [hw, hF, hφ]
      ring

/-- A weighted form eigenfunction supplies its exact weak equation for every
compactly supported H1 test on a bounded open subdomain. -/
theorem form_eigen_local_compact_equation
    {U O : Set (Space d)} (W : Weight U) {w f : Space d → ℝ}
    (hdensity : (fun x => (W.density x : ℝ)) =ᵐ[volume.restrict U] w)
    {lambda : ℝ} (u : graph W) (hu : IsFormEigenfunction W lambda u)
    (hrep : scalarMap W u =ᵐ[W.measure] f)
    (hO : IsOpen O) (hbO : Bornology.IsBounded O) (hOU : O ⊆ U) :
    ∀ (v : Space d → ℝ) (Q : Space d → Space d),
      HasH1Gradient O v Q → HasCompactSupport v → tsupport v ⊆ O →
      (∫ x in O, w x * inner ℝ (gradientMap W u x) (Q x)) =
        lambda * ∫ x in O, w x * f x * v x := by
  have hform : ∀ z : graph W,
      energy W u z = inner ℝ (lambda • scalarMap W u) (scalarMap W z) := by
    intro z
    rw [real_inner_smul_left, ← variational_energy]
    exact hu.2 z
  have hglobal0 := form_equation_neumann W hdensity u
    (lambda • scalarMap W u) hform
  have hDu : Sobolev.gradientMap U (toBaseGraph W u)
      =ᵐ[volume.restrict U] gradientMap W u :=
    W.ae_iff.mp (gradient_toBaseGraph_ae W u)
  have hF : W.toBase ℝ (lambda • scalarMap W u)
      =ᵐ[volume.restrict U] (fun x => lambda * f x) := by
    filter_upwards [W.toBase_ae ℝ (lambda • scalarMap W u),
      W.ae_iff.mp (Lp.coeFn_smul lambda (scalarMap W u)),
      W.ae_iff.mp hrep] with x hbase hsmul hfx
    rw [hbase, hsmul, Pi.smul_apply, smul_eq_mul, hfx]
  have hglobal : NeumannEquation U w (gradientMap W u)
      (fun x => lambda * f x) := hglobal0.congr hDu hF
  intro v Q hv hvc hvs
  have hlocal := hglobal.local_compact_test hO hOU hO hbO
    inter_subset_right hvc hvs hv
      (Eventually.of_forall fun _ hx => image_eq_zero_of_notMem_tsupport hx)
  calc
    (∫ x in O, w x * inner ℝ (gradientMap W u x) (Q x)) =
        ∫ x in O, inner ℝ (w x • gradientMap W u x) (Q x) := by
      apply integral_congr_ae
      exact Eventually.of_forall fun x => by
        symm
        change inner ℝ (w x • gradientMap W u x) (Q x) =
          w x * inner ℝ (gradientMap W u x) (Q x)
        rw [real_inner_smul_left]
    _ = ∫ x in O, (w x * (lambda * f x)) * v x := hlocal
    _ = lambda * ∫ x in O, w x * f x * v x := by
      rw [← integral_const_mul]
      apply integral_congr_ae
      exact Eventually.of_forall fun x => by ring

end WeightedSobolev
end HotSpots
