import HotSpots.Sobolev.WeakGradient.DomainSobolev

/-! Restriction to a subdomain is a contraction of actual Sobolev graphs. -/

noncomputable section
set_option autoImplicit false
open MeasureTheory Set Filter

namespace HotSpots

namespace MeasureRestriction

variable {α E : Type*} [MeasurableSpace α] [NormedAddCommGroup E] [NormedSpace ℝ E]
  {μ ν : Measure α}

def l2 (h : μ ≤ ν) : Lp E 2 ν →L[ℝ] Lp E 2 μ :=
  Lp.LpToLpOfMeasureLeSMul (c := 1) (by simp) (by simpa using h)

theorem l2_ae (h : μ ≤ ν) (f : Lp E 2 ν) : l2 h f =ᵐ[μ] f :=
  Lp.coeFn_LpToLpOfMeasureLeSMul _ _ _

theorem l2_norm_le (h : μ ≤ ν) (f : Lp E 2 ν) : ‖l2 h f‖ ≤ ‖f‖ := by
  have hop : ‖(l2 h : Lp E 2 ν →L[ℝ] Lp E 2 μ)‖ ≤ 1 := by
    simpa only [l2, ENNReal.toReal_one, Real.one_rpow] using
      (Lp.norm_LpToLpOfMeasureLeSMul_le (E := E) (p := 2) (c := 1) (by simp) (by simpa using h))
  exact ((l2 h).le_opNorm f).trans (by simpa using mul_le_mul_of_nonneg_right hop (norm_nonneg f))

end MeasureRestriction

namespace Sobolev

variable {d : ℕ} {K U : Set (Space d)}

def restrictionAmbient (hUK : U ⊆ K) : Ambient K →ₗ[ℝ] Ambient U :=
  ((MeasureRestriction.l2 (E := ℝ) (Measure.restrict_mono hUK le_rfl)).toLinearMap.prodMap
    (MeasureRestriction.l2 (E := Space d) (Measure.restrict_mono hUK le_rfl)).toLinearMap).withLpMap 2

theorem restrictionAmbient_mem (hUK : U ⊆ K) (u : graph K) :
    restrictionAmbient hUK u.val ∈ graph U := by
  apply (mem_graph_iff _).mpr
  exact ((hasH1Gradient u).restrict hUK).congr
    (MeasureRestriction.l2_ae (Measure.restrict_mono hUK le_rfl) (scalarMap K u)).symm
    (MeasureRestriction.l2_ae (Measure.restrict_mono hUK le_rfl) (gradientMap K u)).symm

theorem restrictionAmbient_norm_le (hUK : U ⊆ K) (F : Ambient K) :
    ‖restrictionAmbient hUK F‖ ≤ ‖F‖ := by
  apply (sq_le_sq₀ (norm_nonneg _) (norm_nonneg _)).mp
  rw [WithLp.prod_norm_sq_eq_of_L2, WithLp.prod_norm_sq_eq_of_L2]
  exact add_le_add
    ((sq_le_sq₀ (norm_nonneg _) (norm_nonneg _)).mpr
      (MeasureRestriction.l2_norm_le (Measure.restrict_mono hUK le_rfl) F.fst))
    ((sq_le_sq₀ (norm_nonneg _) (norm_nonneg _)).mpr
      (MeasureRestriction.l2_norm_le (Measure.restrict_mono hUK le_rfl) F.snd))

def restrict (hUK : U ⊆ K) : graph K →L[ℝ] graph U :=
  LinearMap.mkContinuous
    { toFun u := ⟨restrictionAmbient hUK u.val, restrictionAmbient_mem hUK u⟩
      map_add' u v := Subtype.ext ((restrictionAmbient hUK).map_add u.val v.val)
      map_smul' c u := Subtype.ext ((restrictionAmbient hUK).map_smul c u.val) }
    1 (fun u => by
      change ‖restrictionAmbient hUK u.val‖ ≤ 1 * ‖u.val‖
      rw [one_mul]
      exact restrictionAmbient_norm_le hUK u.val)

theorem restrict_scalar (hUK : U ⊆ K) (u : graph K) :
    scalarMap U (restrict hUK u) =ᵐ[volume.restrict U] scalarMap K u :=
  MeasureRestriction.l2_ae (Measure.restrict_mono hUK le_rfl) (scalarMap K u)

theorem restrict_gradient (hUK : U ⊆ K) (u : graph K) :
    gradientMap U (restrict hUK u) =ᵐ[volume.restrict U] gradientMap K u :=
  MeasureRestriction.l2_ae (Measure.restrict_mono hUK le_rfl) (gradientMap K u)

theorem restrict_norm_le (hUK : U ⊆ K) (u : graph K) : ‖restrict hUK u‖ ≤ ‖u‖ :=
  restrictionAmbient_norm_le hUK u.val

theorem graph_ext {u v : graph K} (hs : scalarMap K u = scalarMap K v)
    (hg : gradientMap K u = gradientMap K v) : u = v :=
  Subtype.ext ((WithLp.equiv 2 _).injective (Prod.ext hs hg))

theorem ofHasH1Gradient_congr {f g : Space d → ℝ} {G H : Space d → Space d}
    (hf : HasH1Gradient K f G) (hg : HasH1Gradient K g H)
    (hs : f =ᵐ[volume.restrict K] g) (hv : G =ᵐ[volume.restrict K] H) :
    ofHasH1Gradient hf = ofHasH1Gradient hg := by
  apply graph_ext
  · exact Lp.ext ((scalar_ofHasH1Gradient hf).trans (hs.trans (scalar_ofHasH1Gradient hg).symm))
  · exact Lp.ext ((gradient_ofHasH1Gradient hf).trans (hv.trans (gradient_ofHasH1Gradient hg).symm))

theorem restrict_ofHasH1Gradient (hUK : U ⊆ K) {f : Space d → ℝ} {G : Space d → Space d}
    (hf : HasH1Gradient K f G) : restrict hUK (ofHasH1Gradient hf) = ofHasH1Gradient (hf.restrict hUK) := by
  apply graph_ext
  · apply Lp.ext
    exact (restrict_scalar hUK _).trans
      (((scalar_ofHasH1Gradient hf).filter_mono (ae_mono (Measure.restrict_mono hUK le_rfl))).trans
        (scalar_ofHasH1Gradient (hf.restrict hUK)).symm)
  · apply Lp.ext
    exact (restrict_gradient hUK _).trans
      (((gradient_ofHasH1Gradient hf).filter_mono (ae_mono (Measure.restrict_mono hUK le_rfl))).trans
        (gradient_ofHasH1Gradient (hf.restrict hUK)).symm)

end Sobolev
end HotSpots
