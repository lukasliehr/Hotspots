import HotSpots.Barrel.OuterTrace.BarrelGraphRays
import HotSpots.Barrel.OuterTrace.IntervalEndpointGeneral

/-! A measurable endpoint formula for the actual ray sections, independent
of every local AC representative used to describe it. -/
noncomputable section
set_option autoImplicit false
open MeasureTheory Set Filter
open scoped ENNReal Topology

namespace HotSpots.Barrel

variable {β : Type*} [MeasurableSpace β] (ν : Measure β) [SFinite ν]
  {p : ℕ} [NeZero p] (hp : 0 < p)

def rayEndpoint (f g : ℝ × β → ℝ) (y : β) : ℝ :=
  RealLine.rightEndpointOn (1 / 2) 1 (fun s => f (s, y)) (fun s => g (s, y))

include hp in
theorem rayEndpoint_aestronglyMeasurable {f g : ℝ × β → ℝ}
    (hf : MemLp f 2 ((beta p).prod ν)) (hg : MemLp g 2 ((beta p).prod ν)) :
    AEStronglyMeasurable (rayEndpoint f g) ν := by
  have hc := raySlabConstant_ne_top hp (by norm_num : (0 : ℝ) < 1 / 2)
  have hm := raySlab_dominated ν hp (by norm_num : (0 : ℝ) < 1 / 2)
  have hfm := (hf.of_measure_le_smul hc hm).aestronglyMeasurable
  have hgm := (hg.of_measure_le_smul hc hm).aestronglyMeasurable
  have hi {q : ℝ × β → ℝ}
      (hq : AEStronglyMeasurable q ((volume.restrict (Ioo (1 / 2 : ℝ) 1)).prod ν)) :
      AEStronglyMeasurable (fun y => ∫ s in Ioo (1 / 2 : ℝ) 1, q (s, y)) ν := by
    exact hq.prod_swap.integral_prod_right'
  have hgi : AEStronglyMeasurable (fun z : ℝ × β => (z.1 - 1 / 2) * g z)
      ((volume.restrict (Ioo (1 / 2 : ℝ) 1)).prod ν) :=
    (measurable_fst.sub measurable_const).aestronglyMeasurable.mul hgm
  exact ((hi hfm).add (hi hgi)).const_mul _

include hp in
theorem rayEndpoint_eq {f g : ℝ × β → ℝ} {H : ℝ → ℝ} {y : β}
    (hac : ∀ a ∈ Ioo (0 : ℝ) 1, AbsolutelyContinuousOnInterval H a 1)
    (he : H =ᵐ[beta p] (fun s => f (s, y)))
    (hd : ∀ a ∈ Ioo (0 : ℝ) 1,
      deriv H =ᵐ[volume.restrict (Ioo a 1)] (fun s => g (s, y))) :
    rayEndpoint f g y = H 1 := by
  have hm : volume.restrict (Ioo (1 / 2 : ℝ) 1) ≪ beta p :=
    Measure.absolutelyContinuous_of_le_smul
      (beta_slab_dominated hp (by norm_num : (0 : ℝ) < 1 / 2))
  exact RealLine.rightEndpointOn_eq (by norm_num : (1 / 2 : ℝ) < 1)
    (hac _ (by constructor <;> norm_num)) (hm.ae_eq he)
    (hd _ (by constructor <;> norm_num))

include hp in
theorem rayEndpoint_eq_of_continuous {f g : ℝ × β → ℝ} {H F : ℝ → ℝ} {y : β}
    (hac : ∀ a ∈ Ioo (0 : ℝ) 1, AbsolutelyContinuousOnInterval H a 1)
    (he : H =ᵐ[beta p] (fun s => f (s, y)))
    (hd : ∀ a ∈ Ioo (0 : ℝ) 1,
      deriv H =ᵐ[volume.restrict (Ioo a 1)] (fun s => g (s, y)))
    (hF : ContinuousOn F (Icc (1 / 2 : ℝ) 1))
    (hFe : F =ᵐ[beta p] (fun s => f (s, y))) :
    rayEndpoint f g y = F 1 := by
  have hm : volume.restrict (Ioo (1 / 2 : ℝ) 1) ≪ beta p :=
    Measure.absolutelyContinuous_of_le_smul
      (beta_slab_dominated hp (by norm_num : (0 : ℝ) < 1 / 2))
  exact RealLine.rightEndpointOn_eq_of_continuous (by norm_num : (1 / 2 : ℝ) < 1)
    (hac _ (by constructor <;> norm_num)) (hm.ae_eq he)
    (hd _ (by constructor <;> norm_num)) hF (hm.ae_eq hFe)

include hp in
theorem rayEndpoint_congr_of_local_ac
    {f g f' g' : ℝ × β → ℝ}
    (hfg : f =ᵐ[(beta p).prod ν] f')
    (h : ∀ᵐ y ∂ν, ∃ H : ℝ → ℝ,
      (∀ a ∈ Ioo (0 : ℝ) 1, AbsolutelyContinuousOnInterval H a 1) ∧
      H =ᵐ[beta p] (fun s => f (s, y)) ∧
      (∀ a ∈ Ioo (0 : ℝ) 1, deriv H =ᵐ[volume.restrict (Ioo a 1)] (fun s => g (s, y))))
    (h' : ∀ᵐ y ∂ν, ∃ H : ℝ → ℝ,
      (∀ a ∈ Ioo (0 : ℝ) 1, AbsolutelyContinuousOnInterval H a 1) ∧
      H =ᵐ[beta p] (fun s => f' (s, y)) ∧
      (∀ a ∈ Ioo (0 : ℝ) 1, deriv H =ᵐ[volume.restrict (Ioo a 1)] (fun s => g' (s, y)))) :
    rayEndpoint f g =ᵐ[ν] rayEndpoint f' g' := by
  have he := Measure.ae_ae_of_ae_prod
    ((Measure.measurePreserving_swap (μ := ν) (ν := beta p)).quasiMeasurePreserving.ae_eq hfg)
  filter_upwards [h, h', he] with y hy hy' hey
  change (fun s => f (s, y)) =ᵐ[beta p] (fun s => f' (s, y)) at hey
  obtain ⟨H, hac, hr, hd⟩ := hy
  obtain ⟨H', hac', hr', hd'⟩ := hy'
  rw [rayEndpoint_eq hp hac' hr' hd']
  exact rayEndpoint_eq_of_continuous hp hac hr hd
    (by simpa only [uIcc_of_le (by norm_num : (1 / 2 : ℝ) ≤ 1)] using
      (hac' (1 / 2) (by constructor <;> norm_num)).continuousOn)
    (hr'.trans hey.symm)

include hp in
theorem beta_ray_endpoint_unique {f f' : ℝ × β → ℝ} {T T' : β → ℝ}
    (hff : f =ᵐ[(beta p).prod ν] f')
    (hT : ∀ᵐ y ∂ν, ∃ H : ℝ → ℝ,
      ContinuousOn H (Icc (1 / 2 : ℝ) 1) ∧
        H =ᵐ[beta p] (fun s => f (s, y)) ∧ H 1 = T y)
    (hT' : ∀ᵐ y ∂ν, ∃ H : ℝ → ℝ,
      ContinuousOn H (Icc (1 / 2 : ℝ) 1) ∧
        H =ᵐ[beta p] (fun s => f' (s, y)) ∧ H 1 = T' y) :
    T =ᵐ[ν] T' := by
  have he := Measure.ae_ae_of_ae_prod
    ((Measure.measurePreserving_swap (μ := ν) (ν := beta p)).quasiMeasurePreserving.ae_eq hff)
  have hm : volume.restrict (Ioo (1 / 2 : ℝ) 1) ≪ beta p :=
    Measure.absolutelyContinuous_of_le_smul
      (beta_slab_dominated hp (by norm_num : (0 : ℝ) < 1 / 2))
  filter_upwards [hT, hT', he] with y hy hy' hey
  change (fun s => f (s, y)) =ᵐ[beta p] (fun s => f' (s, y)) at hey
  obtain ⟨H, hc, hr, ht⟩ := hy
  obtain ⟨H', hc', hr', ht'⟩ := hy'
  rw [← ht, ← ht']
  exact RealLine.continuous_representative_unique_interval
    (by norm_num : (1 / 2 : ℝ) < 1) hc hc'
    (hm.ae_eq (hr.trans (hey.trans hr'.symm))) ⟨by norm_num, le_rfl⟩

end HotSpots.Barrel
