import HotSpots.Barrel.OuterTrace.BarrelGraphRayTrace
import HotSpots.Barrel.OuterTrace.BarrelRayBoundaryGeometry

/-! The outer trace agrees with continuous closure values and vanishes
for compactly supported H1 data, without continuity of the original data. -/
noncomputable section
set_option autoImplicit false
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

theorem graphRayTrace_of_continuous_rep
    (hpositive : ∀ x ∈ closure D, 0 < R x) (u : graph (W.onBarrel p ho hR))
    {f : Space (k + p) → ℝ} (hfc : ContinuousOn f (closure (domain p D R)))
    (he : scalarMap (W.onBarrel p ho hR) u =ᵐ[(W.onBarrel p ho hR).measure] f) :
    graphRayTrace hp W ho hR hpos hbound hd u =ᵐ[rayParameterMeasure p D R W.ennDensity]
      (fun y => f (rayAssembly D R (1, y))) := by
  have hr := rayPullback_of_representative hp ho hR hpos W.measurable_ennDensity ℝ
    (scalarMap (W.onBarrel p ho hR) u) he
  have hs := Measure.ae_ae_of_ae_prod
    ((Measure.measurePreserving_swap (μ := rayParameterMeasure p D R W.ennDensity)
      (ν := beta p)).quasiMeasurePreserving.ae_eq hr)
  filter_upwards [graphRay_local_ac hp W ho hR hpos hbound hd u, hs,
    rayParameter_ae_base ho W.ennDensity,
    graphRayTrace_ae hp W ho hR hpos hbound hd u] with y hy hys hyD hyt
  change (fun s => graphRayMap hp W ho hR hpos u (s, y)) =ᵐ[beta p]
    (fun s => f (rayAssembly D R (s, y))) at hys
  obtain ⟨H, hac, hrep, hdH, _, _⟩ := hy
  have hc : ContinuousOn (fun s => f (rayAssembly D R (s, y))) (Icc (1 / 2 : ℝ) 1) :=
    hfc.comp (rayAssembly_contDiff y 1).continuous.continuousOn
      (fun s hs => ray_mem_closure hR hpositive hyD
        ⟨le_trans (by norm_num : (0 : ℝ) ≤ 1 / 2) hs.1, hs.2⟩)
  rw [hyt]
  exact rayEndpoint_eq_of_continuous hp hac hrep hdH hc hys.symm

theorem graphRayTrace_zero_of_compact_support (u : graph (W.onBarrel p ho hR))
    {L : Set (Space (k + p))} (hL : IsCompact L) (hLK : L ⊆ domain p D R)
    (hzero : ∀ᵐ x ∂(W.onBarrel p ho hR).measure,
      x ∉ L → scalarMap (W.onBarrel p ho hR) u x = 0) :
    graphRayTrace hp W ho hR hpos hbound hd u = 0 := by
  have hr := rayPullback_ae hp ho hR hpos W.measurable_ennDensity ℝ
    (scalarMap (W.onBarrel p ho hR) u)
  have hz := (rayAssembly_preserving ho hR hp hpos W.measurable_ennDensity).quasiMeasurePreserving.ae hzero
  have hzr : ∀ᵐ z ∂(beta p).prod (rayParameterMeasure p D R W.ennDensity),
      rayAssembly D R z ∉ L → graphRayMap hp W ho hR hpos u z = 0 := by
    filter_upwards [hr, hz] with z he hz
    intro hn
    change (rayPullback hp ho hR hpos W.measurable_ennDensity ℝ)
      (scalarMap (W.onBarrel p ho hR) u) z = 0
    dsimp only [Function.comp_def] at he
    exact he.trans (hz hn)
  have hs := Measure.ae_ae_of_ae_prod
    ((Measure.measurePreserving_swap (μ := rayParameterMeasure p D R W.ennDensity)
      (ν := beta p)).quasiMeasurePreserving.ae hzr)
  apply Lp.ext
  filter_upwards [graphRay_local_ac hp W ho hR hpos hbound hd u, hs,
    rayParameter_ae_base ho W.ennDensity,
    graphRayTrace_ae hp W ho hR hpos hbound hd u,
    Lp.coeFn_zero ℝ 2 (rayParameterMeasure p D R W.ennDensity)] with y hy hys hyD hyt hzout
  obtain ⟨H, hac, hrep, hdH, _, _⟩ := hy
  obtain ⟨a, ha, havoid⟩ := ray_final_interval_avoids_compact hpos hL hLK hyD
  have hm : volume.restrict (Ioo a 1) ≪ beta p :=
    Measure.absolutelyContinuous_of_le_smul (beta_slab_dominated hp ha.1)
  have hH0 : H =ᵐ[volume.restrict (Ioo a 1)] (fun _ => 0) := by
    filter_upwards [hm.ae_eq hrep, hm.ae_le hys, ae_restrict_mem measurableSet_Ioo]
      with s hs hs0 hsI
    rw [hs]
    exact hs0 (havoid s (Ioo_subset_Icc_self hsI))
  have hc : ContinuousOn H (Icc a 1) := by
    simpa only [uIcc_of_le ha.2.le] using (hac a ha).continuousOn
  have hH1 : H 1 = 0 :=
    RealLine.continuous_representative_unique_interval ha.2 hc continuousOn_const hH0
      ⟨ha.2.le, le_rfl⟩
  rw [hyt, rayEndpoint_eq hp hac hrep hdH, hH1, hzout, Pi.zero_apply]

theorem graphRayTrace_zero_of_supported_weak_pair {f : Space (k + p) → ℝ}
    {G : Space (k + p) → Space (k + p)} (hf : HasH1Gradient (domain p D R) f G)
    (hc : HasCompactSupport f) (hs : tsupport f ⊆ domain p D R) :
    graphRayTrace hp W ho hR hpos hbound hd
      (ofHasH1Gradient (W.onBarrel p ho hR) hf) = 0 := by
  apply graphRayTrace_zero_of_compact_support hp W ho hR hpos hbound hd _
    hc.isCompact hs
  filter_upwards [scalar_ofHasH1Gradient (W.onBarrel p ho hR) hf] with x hx
  intro hn
  rw [hx]
  exact image_eq_zero_of_notMem_tsupport hn

end HotSpots.Barrel
