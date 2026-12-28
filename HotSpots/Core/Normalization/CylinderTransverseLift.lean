import HotSpots.Barrel.Angular.BarrelGraphDensity
import HotSpots.Core.SpectralGap.CylinderTransverseDerivative
import HotSpots.Core.Normalization.ProductProbabilityWeight

/-! Lifting an arbitrary transverse weighted graph element to a cylinder.
The construction uses the exact product marginal and closedness of the
weighted graph, so it applies to the actual Gaussian-ball eigenvectors. -/

noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 1200000
open MeasureTheory Set Filter
open scoped Topology ContDiff

namespace HotSpots.Cylinder

open WeightedSobolev

theorem transverseLift_norm (n : ℕ) (x : Space n) : ‖transverseLift n x‖ = ‖x‖ := by
  apply (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp
  rw [norm_sq_split]
  change ‖(coordinate n (point n (0, x))).1‖ ^ 2 +
      ‖(coordinate n (point n (0, x))).2‖ ^ 2 = ‖x‖ ^ 2
  simp

theorem gradient_transverseLift {n : ℕ} {f : Space n → ℝ} (hf : ContDiff ℝ 1 f)
    (z : Space (n + 1)) :
    gradient (fun z => f (transverse n z)) z =
      transverseLift n (gradient f (transverse n z)) := by
  apply ext_inner_right ℝ
  intro v
  rw [inner_gradient_left]
  have hright : inner ℝ (transverseLift n (gradient f (transverse n z))) v =
      inner ℝ (gradient f (transverse n z)) (transverse n v) := by
    rw [real_inner_comm, inner_transverseLift, real_inner_comm]
  rw [hright, inner_gradient_left]
  exact congrArg (fun L : Space (n + 1) →L[ℝ] ℝ => L v)
    ((hf.differentiable (by simp) _).hasFDerivAt.comp z (transverse n).hasFDerivAt).fderiv

variable {n : ℕ} {B : Set (Space n)} {U : Set (Space (n + 1))}
  (V : Weight B) (W : Weight U)
  (hm : MeasurePreserving (transverse n) W.measure V.measure)

def transverseIncludeL2 {α : Type*} [MeasurableSpace α] (μ : Measure α) (n : ℕ) :
    Lp (Space n) 2 μ →L[ℝ] Lp (Space (n + 1)) 2 μ :=
  (transverseLift n).compLpL 2 μ

theorem transverseIncludeL2_ae {α : Type*} [MeasurableSpace α]
    (μ : Measure α) (n : ℕ) (f : Lp (Space n) 2 μ) :
    transverseIncludeL2 μ n f =ᵐ[μ] (fun x => transverseLift n (f x)) :=
  (transverseLift n).coeFn_compLpL f

def transverseIncludeIsometry {α : Type*} [MeasurableSpace α] (μ : Measure α) (n : ℕ) :
    Lp (Space n) 2 μ →ₗᵢ[ℝ] Lp (Space (n + 1)) 2 μ where
  toLinearMap := (transverseIncludeL2 μ n).toLinearMap
  norm_map' f := by
    apply (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp
    rw [BoundedWeight.l2_norm_sq_integral, BoundedWeight.l2_norm_sq_integral]
    apply integral_congr_ae
    filter_upwards [transverseIncludeL2_ae μ n f] with x hx
    change ‖transverseIncludeL2 μ n f x‖ ^ 2 = ‖f x‖ ^ 2
    rw [hx, transverseLift_norm]

def transverseLiftAmbient : Ambient V →ₗᵢ[ℝ] Ambient W :=
  LinearIsometry.withLpProdMap (p := 2)
    (Lp.compMeasurePreservingₗᵢ (E := ℝ) (p := 2) ℝ (transverse n) hm)
    ((transverseIncludeIsometry W.measure n).comp
      (Lp.compMeasurePreservingₗᵢ (E := Space n) (p := 2) ℝ (transverse n) hm))

theorem transverseLiftAmbient_scalar (u : Ambient V) :
    (transverseLiftAmbient V W hm u).fst =ᵐ[W.measure]
      (fun z => u.fst (transverse n z)) :=
  Lp.coeFn_compMeasurePreserving u.fst hm

theorem transverseLiftAmbient_gradient (u : Ambient V) :
    (transverseLiftAmbient V W hm u).snd =ᵐ[W.measure]
      (fun z => transverseLift n (u.snd (transverse n z))) :=
  ((transverseLift n).coeFn_compLpL _).trans
    ((Lp.coeFn_compMeasurePreserving u.snd hm).fun_comp (transverseLift n))

theorem transverseLiftAmbient_smooth_mem {f : Space n → ℝ} (hf : ContDiff ℝ 1 f)
    (hg : HasH1Gradient B f (gradient f)) :
    transverseLiftAmbient V W hm (ofHasH1Gradient V hg).val ∈ graph W := by
  let u := ofHasH1Gradient V hg
  have hs := (transverseLiftAmbient_scalar V W hm u.val).trans
    (hm.quasiMeasurePreserving.ae_eq (scalar_ofHasH1Gradient V hg))
  have hG := (transverseLiftAmbient_gradient V W hm u.val).trans
    ((hm.quasiMeasurePreserving.ae_eq (gradient_ofHasH1Gradient V hg)).fun_comp
      (transverseLift n))
  have he : gradient (fun z => f (transverse n z)) =
      fun z => transverseLift n (gradient f (transverse n z)) :=
    funext (gradient_transverseLift hf)
  have hsf := (memLp_congr_ae hs).mp (Lp.memLp (transverseLiftAmbient V W hm u.val).fst)
  have hGf := (memLp_congr_ae hG).mp (Lp.memLp (transverseLiftAmbient V W hm u.val).snd)
  simp only [Function.comp_def] at hsf hGf
  rw [← he] at hGf
  have h := hasH1Gradient_of_contDiff (hf.comp (transverse n).contDiff)
    (W.memLp_iff.mp hsf) (W.memLp_iff.mp hGf)
  simp only [Function.comp_def] at h
  rw [he] at h
  exact (mem_graph_iff W _).mpr (h.congr
    (W.base_absolutelyContinuous.ae_eq hs).symm
    (W.base_absolutelyContinuous.ae_eq hG).symm)

theorem transverseLiftAmbient_mem (hd : SmoothGraphDensity V) (u : graph V) :
    transverseLiftAmbient V W hm u.val ∈ graph W := by
  obtain ⟨f, hf, hsm, ht⟩ := hd u
  have hv := ((graph V).subtypeL.continuous.tendsto _).comp ht
  have hout := ((transverseLiftAmbient V W hm).continuous.tendsto _).comp hv
  apply (graph_isClosed W).mem_of_tendsto hout
  exact Eventually.of_forall fun j => transverseLiftAmbient_smooth_mem V W hm
    ((hsm j).1.of_le (by simp)) (hf j)

def transverseGraphLift (hd : SmoothGraphDensity V) : graph V →ₗᵢ[ℝ] graph W where
  toFun u := ⟨transverseLiftAmbient V W hm u.val,
    transverseLiftAmbient_mem V W hm hd u⟩
  map_add' u v := Subtype.ext ((transverseLiftAmbient V W hm).map_add u.val v.val)
  map_smul' c u := Subtype.ext ((transverseLiftAmbient V W hm).map_smul c u.val)
  norm_map' u := (transverseLiftAmbient V W hm).norm_map u.val

theorem transverseGraphLift_scalar (hd : SmoothGraphDensity V) (u : graph V) :
    scalarMap W (transverseGraphLift V W hm hd u) =ᵐ[W.measure]
      (fun z => scalarMap V u (transverse n z)) :=
  transverseLiftAmbient_scalar V W hm u.val

theorem transverseGraphLift_gradient (hd : SmoothGraphDensity V) (u : graph V) :
    gradientMap W (transverseGraphLift V W hm hd u) =ᵐ[W.measure]
      (fun z => transverseLift n (gradientMap V u (transverse n z))) :=
  transverseLiftAmbient_gradient V W hm u.val

end HotSpots.Cylinder

namespace HotSpots.ProductCylinderWeight

open WeightedSobolev

theorem transverse_weighted {n : ℕ} {A : ℝ} {B : Set (Space n)}
    (WI : Weight (Interval.domain A)) (WB : Weight B)
    [IsProbabilityMeasure WI.measure] [IsProbabilityMeasure WB.measure] :
    MeasurePreserving (Cylinder.transverse n) (productWeight WI WB).measure WB.measure := by
  have h := (measurePreserving_snd (μ := WI.measure) (ν := WB.measure)).comp
    (coordinate_weighted WI WB)
  convert h using 1
  ext z i
  rfl

def transverseGraphLift {n : ℕ} {A : ℝ} {B : Set (Space n)}
    (WI : Weight (Interval.domain A)) (WB : Weight B)
    [IsProbabilityMeasure WI.measure] [IsProbabilityMeasure WB.measure]
    (hd : SmoothGraphDensity WB) :
    graph WB →ₗᵢ[ℝ] graph (productWeight WI WB) :=
  Cylinder.transverseGraphLift WB (productWeight WI WB)
    (transverse_weighted WI WB) hd

theorem transverseGraphLift_scalar {n : ℕ} {A : ℝ} {B : Set (Space n)}
    (WI : Weight (Interval.domain A)) (WB : Weight B)
    [IsProbabilityMeasure WI.measure] [IsProbabilityMeasure WB.measure]
    (hd : SmoothGraphDensity WB) (u : graph WB) :
    scalarMap (productWeight WI WB) (transverseGraphLift WI WB hd u) =ᵐ[(productWeight WI WB).measure]
      (fun z => scalarMap WB u (Cylinder.transverse n z)) :=
  Cylinder.transverseGraphLift_scalar WB (productWeight WI WB)
    (transverse_weighted WI WB) hd u

theorem transverseGraphLift_gradient {n : ℕ} {A : ℝ} {B : Set (Space n)}
    (WI : Weight (Interval.domain A)) (WB : Weight B)
    [IsProbabilityMeasure WI.measure] [IsProbabilityMeasure WB.measure]
    (hd : SmoothGraphDensity WB) (u : graph WB) :
    gradientMap (productWeight WI WB) (transverseGraphLift WI WB hd u) =ᵐ[(productWeight WI WB).measure]
      (fun z => Cylinder.transverseLift n (gradientMap WB u (Cylinder.transverse n z))) :=
  Cylinder.transverseGraphLift_gradient WB (productWeight WI WB)
    (transverse_weighted WI WB) hd u

end HotSpots.ProductCylinderWeight
