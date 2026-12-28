import HotSpots.Barrel.OuterTrace.BarrelRayEndpointLinearity

/-! A bounded linear outer trace on the actual weighted barrel graph,
with the sharp fiber-gradient estimate. -/
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 800000
open MeasureTheory Set Filter
open scoped ENNReal NNReal Topology

namespace HotSpots.Barrel
open WeightedSobolev

variable {k p : ℕ} [NeZero p] (hp : 0 < p) {D : Set (Space k)} (W : BaseWeight D)
  (ho : IsOpen D) {R : Space k → ℝ} (hR : ContinuousOn R (closure D))
  (hpos : ∀ x ∈ D, 0 < R x)
  [IsProbabilityMeasure (weightedVolume p D R W.ennDensity)]
  {C : ℝ≥0} (hbound : ∀ x ∈ D, R x ≤ C)
  (hd : SmoothGraphDensity (W.onBarrel p ho hR))

def graphRayTraceL2 (u : graph (W.onBarrel p ho hR)) :
    Lp ℝ 2 (rayParameterMeasure p D R W.ennDensity) :=
  (rayEndpoint_memLp (rayParameterMeasure p D R W.ennDensity) hp
    (Lp.memLp (graphRayMap hp W ho hR hpos u))
    (Lp.memLp (graphRayDerivativeMap hp W ho hR hpos hbound u))
    (graphRay_local_ac hp W ho hR hpos hbound hd u)).toLp
      (rayEndpoint (graphRayMap hp W ho hR hpos u)
        (graphRayDerivativeMap hp W ho hR hpos hbound u))

theorem graphRayTraceL2_ae (u : graph (W.onBarrel p ho hR)) :
    graphRayTraceL2 hp W ho hR hpos hbound hd u =ᵐ[rayParameterMeasure p D R W.ennDensity]
      rayEndpoint (graphRayMap hp W ho hR hpos u)
        (graphRayDerivativeMap hp W ho hR hpos hbound u) :=
  (rayEndpoint_memLp (rayParameterMeasure p D R W.ennDensity) hp
    (Lp.memLp (graphRayMap hp W ho hR hpos u))
    (Lp.memLp (graphRayDerivativeMap hp W ho hR hpos hbound u))
    (graphRay_local_ac hp W ho hR hpos hbound hd u)).coeFn_toLp

theorem graphRayTraceL2_add (u v : graph (W.onBarrel p ho hR)) :
    graphRayTraceL2 hp W ho hR hpos hbound hd (u + v) =
      graphRayTraceL2 hp W ho hR hpos hbound hd u +
        graphRayTraceL2 hp W ho hR hpos hbound hd v := by
  let F := graphRayMap hp W ho hR hpos
  let B := graphRayDerivativeMap hp W ho hR hpos hbound
  have hF : F (u + v) =ᵐ[(beta p).prod (rayParameterMeasure p D R W.ennDensity)]
      (⇑(F u) + ⇑(F v)) := by rw [map_add]; exact Lp.coeFn_add _ _
  have hB : B (u + v) =ᵐ[(beta p).prod (rayParameterMeasure p D R W.ennDensity)]
      (⇑(B u) + ⇑(B v)) := by rw [map_add]; exact Lp.coeFn_add _ _
  have he := rayEndpoint_congr (rayParameterMeasure p D R W.ennDensity) hp hF hB
  have ha := rayEndpoint_add (rayParameterMeasure p D R W.ennDensity) hp
    (Lp.memLp (F u)) (Lp.memLp (B u)) (Lp.memLp (F v)) (Lp.memLp (B v))
  apply Lp.ext
  exact (graphRayTraceL2_ae hp W ho hR hpos hbound hd (u + v)).trans
    (he.trans (ha.trans
      (((graphRayTraceL2_ae hp W ho hR hpos hbound hd u).add
        (graphRayTraceL2_ae hp W ho hR hpos hbound hd v)).symm.trans (Lp.coeFn_add _ _).symm)))

theorem graphRayTraceL2_smul (c : ℝ) (u : graph (W.onBarrel p ho hR)) :
    graphRayTraceL2 hp W ho hR hpos hbound hd (c • u) =
      c • graphRayTraceL2 hp W ho hR hpos hbound hd u := by
  let F := graphRayMap hp W ho hR hpos
  let B := graphRayDerivativeMap hp W ho hR hpos hbound
  have hF : F (c • u) =ᵐ[(beta p).prod (rayParameterMeasure p D R W.ennDensity)]
      c • ⇑(F u) := by rw [map_smul]; exact Lp.coeFn_smul _ _
  have hB : B (c • u) =ᵐ[(beta p).prod (rayParameterMeasure p D R W.ennDensity)]
      c • ⇑(B u) := by rw [map_smul]; exact Lp.coeFn_smul _ _
  have he := rayEndpoint_congr (rayParameterMeasure p D R W.ennDensity) hp hF hB
  rw [rayEndpoint_smul] at he
  apply Lp.ext
  exact (graphRayTraceL2_ae hp W ho hR hpos hbound hd (c • u)).trans
    (he.trans (((graphRayTraceL2_ae hp W ho hR hpos hbound hd u).const_smul c).symm.trans
      (Lp.coeFn_smul c _).symm))

theorem graphRayTraceL2_norm_sq_le (u : graph (W.onBarrel p ho hR)) :
    ‖graphRayTraceL2 hp W ho hR hpos hbound hd u‖ ^ 2 ≤
      2 * ‖scalarMap (W.onBarrel p ho hR) u‖ ^ 2 +
      (8 * (C : ℝ) ^ 2 / (p : ℝ) ^ 2) *
        ‖fiberL2 (weightedVolume p D R W.ennDensity) k p
          (gradientMap (W.onBarrel p ho hR) u)‖ ^ 2 := by
  have hi := integral_rayEndpoint_sq_le (rayParameterMeasure p D R W.ennDensity) hp
    (Lp.memLp (graphRayMap hp W ho hR hpos u))
    (Lp.memLp (graphRayDerivativeMap hp W ho hR hpos hbound u))
    (graphRay_local_ac hp W ho hR hpos hbound hd u)
  have ht : ‖graphRayTraceL2 hp W ho hR hpos hbound hd u‖ ^ 2 =
      ∫ y, ‖rayEndpoint (graphRayMap hp W ho hR hpos u)
        (graphRayDerivativeMap hp W ho hR hpos hbound u) y‖ ^ 2
          ∂rayParameterMeasure p D R W.ennDensity := by
    rw [BoundedWeight.l2_norm_sq_integral]
    exact integral_congr_ae ((graphRayTraceL2_ae hp W ho hR hpos hbound hd u).mono
      fun y hy => congrArg (fun x : ℝ => ‖x‖ ^ 2) hy)
  rw [← ht, ← BoundedWeight.l2_norm_sq_integral, ← BoundedWeight.l2_norm_sq_integral] at hi
  have hF : ‖graphRayMap hp W ho hR hpos u‖ = ‖scalarMap (W.onBarrel p ho hR) u‖ :=
    rayPullback_norm hp ho hR hpos W.measurable_ennDensity ℝ _
  have hB := rayDerivativeMap_norm_le hp ho hR hpos W.measurable_ennDensity hbound
    (gradientMap (W.onBarrel p ho hR) u)
  rw [hF] at hi
  have hs := pow_le_pow_left₀ (norm_nonneg _) hB 2
  have hh := hi.trans (add_le_add le_rfl (mul_le_mul_of_nonneg_left hs (by positivity)))
  rw [mul_pow] at hh
  have halg : (8 / (p : ℝ) ^ 2) * ((C : ℝ) ^ 2 *
      ‖fiberL2 (weightedVolume p D R W.ennDensity) k p
        (gradientMap (W.onBarrel p ho hR) u)‖ ^ 2) =
      (8 * (C : ℝ) ^ 2 / (p : ℝ) ^ 2) *
      ‖fiberL2 (weightedVolume p D R W.ennDensity) k p
        (gradientMap (W.onBarrel p ho hR) u)‖ ^ 2 := by ring
  rw [halg] at hh
  exact hh

theorem graphRayTraceL2_norm_le (u : graph (W.onBarrel p ho hR)) :
    ‖graphRayTraceL2 hp W ho hR hpos hbound hd u‖ ≤
      Real.sqrt (2 + 8 * (C : ℝ) ^ 2 / (p : ℝ) ^ 2) * ‖u‖ := by
  have hs := pow_le_pow_left₀ (norm_nonneg _) (norm_scalarMap_le (W.onBarrel p ho hR) u) 2
  have hg := pow_le_pow_left₀ (norm_nonneg _)
    ((fiberL2_norm_le (weightedVolume p D R W.ennDensity) k p
      (gradientMap (W.onBarrel p ho hR) u)).trans
        (norm_gradientMap_le (W.onBarrel p ho hR) u)) 2
  have ht := (graphRayTraceL2_norm_sq_le hp W ho hR hpos hbound hd u).trans
    (add_le_add (mul_le_mul_of_nonneg_left hs (by norm_num))
      (mul_le_mul_of_nonneg_left hg (by positivity)))
  apply (sq_le_sq₀ (norm_nonneg _) (by positivity)).mp
  rw [mul_pow, Real.sq_sqrt (by positivity), add_mul]
  exact ht

def graphRayTrace : graph (W.onBarrel p ho hR) →L[ℝ]
    Lp ℝ 2 (rayParameterMeasure p D R W.ennDensity) :=
  LinearMap.mkContinuous
    { toFun := graphRayTraceL2 hp W ho hR hpos hbound hd
      map_add' := graphRayTraceL2_add hp W ho hR hpos hbound hd
      map_smul' := fun c u => by simpa using graphRayTraceL2_smul hp W ho hR hpos hbound hd c u }
    (Real.sqrt (2 + 8 * (C : ℝ) ^ 2 / (p : ℝ) ^ 2))
    (graphRayTraceL2_norm_le hp W ho hR hpos hbound hd)

theorem graphRayTrace_ae (u : graph (W.onBarrel p ho hR)) :
    graphRayTrace hp W ho hR hpos hbound hd u =ᵐ[rayParameterMeasure p D R W.ennDensity]
      rayEndpoint (graphRayMap hp W ho hR hpos u)
        (graphRayDerivativeMap hp W ho hR hpos hbound u) :=
  graphRayTraceL2_ae hp W ho hR hpos hbound hd u

end HotSpots.Barrel
