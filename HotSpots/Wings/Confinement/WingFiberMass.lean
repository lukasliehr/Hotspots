import HotSpots.Wings.Confinement.GaussianTailSquare
import HotSpots.Sobolev.Cylinder.SlabMeasureSplit

/-! The transition and pure-tail estimates combine with the exact K and J
coefficients, for every actual absolutely continuous wing fiber. -/

noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 800000
open MeasureTheory Set Filter

namespace HotSpots.Wing

open RealLine

theorem fiber_mass_bound {a L ell r : ℝ} (ha : 0 ≤ a) (haL : a < L)
    (hell : 0 < ell) (hr : 0 < r) (hr1 : r ≤ 1) {F g w : ℝ → ℝ}
    (hF : AbsolutelyContinuousOnInterval F 0 L)
    (hg : MemLp g 2 (volume.restrict (Ioo 0 L)))
    (hd : deriv F =ᵐ[volume.restrict (Ioo 0 L)] g)
    (hw : ContinuousOn w (Icc 0 L)) (hp : ∀ x ∈ Icc 0 L, 0 ≤ w x)
    (hm : AntitoneOn w (Icc 0 L))
    (hPure : ∀ x ∈ Icc a L, w x = Real.exp (-ell * x ^ 2 / (2 * r))) :
    (∫ x in Ioo 0 L, w x * F x ^ 2) ≤
      (2 * a + 12 / Real.sqrt ell) * w 0 * F 0 ^ 2 +
        (a ^ 2 + 12 * a / Real.sqrt ell + 2 / ell) * ∫ x in Ioo 0 L, w x * g x ^ 2 := by
  have hL := ha.trans haL.le
  have hsub0 : Ioo 0 a ⊆ Ioo 0 L := Ioo_subset_Ioo le_rfl haL.le
  have hsub1 : Ioo a L ⊆ Ioo 0 L := Ioo_subset_Ioo ha le_rfl
  have hcc0 : Icc 0 a ⊆ Icc 0 L := Icc_subset_Icc le_rfl haL.le
  have hcc1 : Icc a L ⊆ Icc 0 L := Icc_subset_Icc ha le_rfl
  have hac0 : uIcc 0 a ⊆ uIcc 0 L := by simpa only [uIcc_of_le ha, uIcc_of_le hL] using hcc0
  have hac1 : uIcc a L ⊆ uIcc 0 L := by simpa only [uIcc_of_le haL.le, uIcc_of_le hL] using hcc1
  have hg0 := hg.mono_measure (Measure.restrict_mono_set volume hsub0)
  have hg1 := hg.mono_measure (Measure.restrict_mono_set volume hsub1)
  have hd0 := ae_restrict_of_ae_restrict_of_subset hsub0 hd
  have hd1 := ae_restrict_of_ae_restrict_of_subset hsub1 hd
  have hw0 := hw.mono hcc0
  have hp0 := fun x hx => hp x (hcc0 hx)
  have hm0 := hm.mono hcc0
  have htransition := monotone_weight_mass ha (hF.mono hac0) hg0 hd0 hw0 hp0 hm0
  have hentrance := monotone_weight_pointwise ha ⟨ha, le_rfl⟩ (hF.mono hac0) hg0 hd0 hw0 hp0 hm0
  have htail := gaussian_tail_square ha haL hell hr hr1 (hF.mono hac1) hg1 hd1
  have he (q : ℝ → ℝ) : (∫ x in Ioo a L, Real.exp (-ell * x ^ 2 / (2 * r)) * q x ^ 2) =
      ∫ x in Ioo a L, w x * q x ^ 2 := by
    apply integral_congr_ae
    filter_upwards [ae_restrict_mem measurableSet_Ioo] with x hx
    rw [hPure x (Ioo_subset_Icc_self hx)]
  rw [he F, he g, ← hPure a ⟨le_rfl, haL.le⟩] at htail
  have hFi : IntegrableOn (fun x => w x * F x ^ 2) (Ioo 0 L) := by
    apply continuous_weight_square_integrable hw
    apply continuous_memLp_interval
    simpa only [uIcc_of_le hL] using hF.continuousOn
  have hGi := continuous_weight_square_integrable hw hg
  have hsplit (q : ℝ → ℝ) (hq : IntegrableOn q (Ioo 0 L)) :
      (∫ x in Ioo 0 L, q x) = (∫ x in Ioo 0 a, q x) + ∫ x in Ioo a L, q x := by
    rw [interval_measure_split ha haL.le]
    exact integral_add_measure (hq.mono_set hsub0) (hq.mono_set hsub1)
  have hE0 : 0 ≤ ∫ x in Ioo 0 a, w x * g x ^ 2 := by
    apply integral_nonneg_of_ae
    filter_upwards [ae_restrict_mem measurableSet_Ioo] with x hx
    exact mul_nonneg (hp x (hcc0 (Ioo_subset_Icc_self hx))) (sq_nonneg _)
  have hE1 : 0 ≤ ∫ x in Ioo a L, w x * g x ^ 2 := by
    apply integral_nonneg_of_ae
    filter_upwards [ae_restrict_mem measurableSet_Ioo] with x hx
    exact mul_nonneg (hp x (hcc1 (Ioo_subset_Icc_self hx))) (sq_nonneg _)
  have hentrance' := mul_le_mul_of_nonneg_left hentrance
    (show 0 ≤ 6 / Real.sqrt ell by positivity)
  rw [hsplit _ hFi, hsplit _ hGi]
  have hco0 : 0 ≤ a ^ 2 + 12 * a / Real.sqrt ell := by positivity
  have hco1 : 0 ≤ 2 / ell := by positivity
  simp only [div_eq_mul_inv] at htail hentrance' hco0 hco1 ⊢
  nlinarith [mul_nonneg hco0 hE1, mul_nonneg hco1 hE0]

theorem fiber_mass_exact_constants {C L ell r : ℝ} (hC : 0 < C) (hell : 0 < ell)
    (haL : C / Real.sqrt ell < L) (hr : 0 < r) (hr1 : r ≤ 1) {F g w : ℝ → ℝ}
    (hF : AbsolutelyContinuousOnInterval F 0 L)
    (hg : MemLp g 2 (volume.restrict (Ioo 0 L)))
    (hd : deriv F =ᵐ[volume.restrict (Ioo 0 L)] g)
    (hw : ContinuousOn w (Icc 0 L)) (hp : ∀ x ∈ Icc 0 L, 0 ≤ w x)
    (hm : AntitoneOn w (Icc 0 L))
    (hPure : ∀ x ∈ Icc (C / Real.sqrt ell) L, w x = Real.exp (-ell * x ^ 2 / (2 * r))) :
    (∫ x in Ioo 0 L, w x * F x ^ 2) ≤
      ((2 * C + 12) / Real.sqrt ell) * w 0 * F 0 ^ 2 +
        ((C ^ 2 + 12 * C + 2) / ell) * ∫ x in Ioo 0 L, w x * g x ^ 2 := by
  have hroot := Real.sqrt_pos.mpr hell
  have h := fiber_mass_bound (div_pos hC hroot).le haL hell hr hr1 hF hg hd hw hp hm hPure
  have hK : 2 * (C / Real.sqrt ell) + 12 / Real.sqrt ell = (2 * C + 12) / Real.sqrt ell := by ring
  have hJ : (C / Real.sqrt ell) ^ 2 + 12 * (C / Real.sqrt ell) / Real.sqrt ell + 2 / ell =
      (C ^ 2 + 12 * C + 2) / ell := by
    rw [div_pow, Real.sq_sqrt hell.le]
    have he : 12 * (C / Real.sqrt ell) / Real.sqrt ell = 12 * C / ell := by
      field_simp [hroot.ne', hell.ne']
      nlinarith [Real.sq_sqrt hell.le]
    rw [he]
    ring
  rwa [hK, hJ] at h

end HotSpots.Wing
