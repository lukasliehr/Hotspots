import HotSpots.Barrel.Angular.BarrelL2Components
import HotSpots.Barrel.Angular.BarrelGraphDensity

/-! The base-coordinate lift preserves the actual weak graph. Smooth ambient
approximants pass through the exact marginal isometry and graph closedness. -/

noncomputable section
set_option autoImplicit false
open MeasureTheory Set Filter
open scoped Topology ContDiff

namespace HotSpots.Barrel
open WeightedSobolev

theorem baseInclusion_norm (k p : ℕ) (x : Space k) : ‖baseInclusion k p x‖ = ‖x‖ := by
  apply (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp
  rw [coordinates_norm_square, baseInclusion_coordinates, norm_zero, zero_pow (by decide), add_zero]

def includeBaseIsometry {α : Type*} [MeasurableSpace α] (μ : Measure α) (k p : ℕ) :
    Lp (Space k) 2 μ →ₗᵢ[ℝ] Lp (Space (k + p)) 2 μ where
  toLinearMap := (includeBaseL2 μ k p).toLinearMap
  norm_map' f := by
    apply (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp
    rw [BoundedWeight.l2_norm_sq_integral, BoundedWeight.l2_norm_sq_integral]
    apply integral_congr_ae
    filter_upwards [includeBaseL2_ae μ k p f] with x hx
    change ‖includeBaseL2 μ k p f x‖ ^ 2 = ‖f x‖ ^ 2
    rw [hx, baseInclusion_norm]

theorem gradient_baseLift {k p : ℕ} {f : Space k → ℝ} (hf : ContDiff ℝ 1 f)
    (z : Space (k + p)) :
    gradient (fun z => f (baseMap k p z)) z = baseInclusion k p (gradient f (baseMap k p z)) := by
  apply ext_inner_right ℝ
  intro v
  rw [inner_gradient_left, baseInclusion_inner, inner_gradient_left]
  exact congrArg (fun L : Space (k + p) →L[ℝ] ℝ => L v)
    ((hf.differentiable (by simp) _).hasFDerivAt.comp z (baseMap k p).hasFDerivAt).fderiv

variable {k p : ℕ} {D : Set (Space k)} {U : Set (Space (k + p))}
  (V : Weight D) (W : Weight U)
  (hm : MeasurePreserving (baseMap k p) W.measure V.measure)

def baseLiftAmbient : Ambient V →ₗᵢ[ℝ] Ambient W :=
  LinearIsometry.withLpProdMap (p := 2)
    (Lp.compMeasurePreservingₗᵢ (E := ℝ) (p := 2) ℝ (baseMap k p) hm)
    ((includeBaseIsometry W.measure k p).comp
      (Lp.compMeasurePreservingₗᵢ (E := Space k) (p := 2) ℝ (baseMap k p) hm))

theorem baseLiftAmbient_scalar (u : Ambient V) :
    (baseLiftAmbient V W hm u).fst =ᵐ[W.measure] (fun z => u.fst (baseMap k p z)) :=
  Lp.coeFn_compMeasurePreserving u.fst hm

theorem baseLiftAmbient_gradient (u : Ambient V) :
    (baseLiftAmbient V W hm u).snd =ᵐ[W.measure]
      (fun z => baseInclusion k p (u.snd (baseMap k p z))) :=
  (includeBaseL2_ae W.measure k p _).trans
    ((Lp.coeFn_compMeasurePreserving u.snd hm).fun_comp (baseInclusion k p))

theorem baseLiftAmbient_smooth_mem {f : Space k → ℝ} (hf : ContDiff ℝ 1 f)
    (hg : HasH1Gradient D f (gradient f)) :
    baseLiftAmbient V W hm (ofHasH1Gradient V hg).val ∈ graph W := by
  let u := ofHasH1Gradient V hg
  have hs := (baseLiftAmbient_scalar V W hm u.val).trans
    (hm.quasiMeasurePreserving.ae_eq (scalar_ofHasH1Gradient V hg))
  have hG := (baseLiftAmbient_gradient V W hm u.val).trans
    ((hm.quasiMeasurePreserving.ae_eq (gradient_ofHasH1Gradient V hg)).fun_comp (baseInclusion k p))
  have he : gradient (fun z => f (baseMap k p z)) =
      fun z => baseInclusion k p (gradient f (baseMap k p z)) := funext (gradient_baseLift hf)
  have hsf := (memLp_congr_ae hs).mp (Lp.memLp (baseLiftAmbient V W hm u.val).fst)
  have hGf := (memLp_congr_ae hG).mp (Lp.memLp (baseLiftAmbient V W hm u.val).snd)
  simp only [Function.comp_def] at hsf hGf
  rw [← he] at hGf
  have h := hasH1Gradient_of_contDiff (hf.comp (baseMap k p).contDiff)
    (W.memLp_iff.mp hsf) (W.memLp_iff.mp hGf)
  simp only [Function.comp_def] at h
  rw [he] at h
  exact (mem_graph_iff W _).mpr (h.congr
    (W.base_absolutelyContinuous.ae_eq hs).symm
    (W.base_absolutelyContinuous.ae_eq hG).symm)

theorem baseLiftAmbient_mem (hd : SmoothGraphDensity V) (u : graph V) :
    baseLiftAmbient V W hm u.val ∈ graph W := by
  obtain ⟨f, hf, hsm, ht⟩ := hd u
  have hv := ((graph V).subtypeL.continuous.tendsto _).comp ht
  have hout := ((baseLiftAmbient V W hm).continuous.tendsto _).comp hv
  apply (graph_isClosed W).mem_of_tendsto hout
  exact Eventually.of_forall fun j => baseLiftAmbient_smooth_mem V W hm
    ((hsm j).1.of_le (by simp)) (hf j)

def baseLift (hd : SmoothGraphDensity V) : graph V →ₗᵢ[ℝ] graph W where
  toFun u := ⟨baseLiftAmbient V W hm u.val, baseLiftAmbient_mem V W hm hd u⟩
  map_add' u v := Subtype.ext ((baseLiftAmbient V W hm).map_add u.val v.val)
  map_smul' c u := Subtype.ext ((baseLiftAmbient V W hm).map_smul c u.val)
  norm_map' u := (baseLiftAmbient V W hm).norm_map u.val

theorem baseLift_scalar (hd : SmoothGraphDensity V) (u : graph V) :
    scalarMap W (baseLift V W hm hd u) =ᵐ[W.measure]
      (fun z => scalarMap V u (baseMap k p z)) := baseLiftAmbient_scalar V W hm u.val

theorem baseLift_gradient (hd : SmoothGraphDensity V) (u : graph V) :
    gradientMap W (baseLift V W hm hd u) =ᵐ[W.measure]
      (fun z => baseInclusion k p (gradientMap V u (baseMap k p z))) :=
  baseLiftAmbient_gradient V W hm u.val

theorem baseLift_scalar_norm (hd : SmoothGraphDensity V) (u : graph V) :
    ‖scalarMap W (baseLift V W hm hd u)‖ = ‖scalarMap V u‖ :=
  (Lp.compMeasurePreservingₗᵢ (E := ℝ) (p := 2) ℝ (baseMap k p) hm).norm_map _

theorem baseLift_energy (hd : SmoothGraphDensity V) (u v : graph V) :
    energy W (baseLift V W hm hd u) (baseLift V W hm hd v) = energy V u v :=
  ((includeBaseIsometry W.measure k p).comp
    (Lp.compMeasurePreservingₗᵢ (E := Space k) (p := 2) ℝ (baseMap k p) hm)).inner_map_map _ _

theorem baseLift_mean (hd : SmoothGraphDensity V) (u : graph V) :
    ∫ z, scalarMap W (baseLift V W hm hd u) z ∂W.measure = ∫ x, scalarMap V u x ∂V.measure := by
  rw [integral_congr_ae (baseLift_scalar V W hm hd u)]
  have hmeas : AEStronglyMeasurable (scalarMap V u) (Measure.map (baseMap k p) W.measure) := by
    rw [hm.map_eq]
    exact Lp.aestronglyMeasurable _
  have h := integral_map hm.measurable.aemeasurable hmeas
  rw [hm.map_eq] at h
  exact h.symm

end HotSpots.Barrel
