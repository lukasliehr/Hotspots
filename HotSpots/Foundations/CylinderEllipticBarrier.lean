import HotSpots.Foundations.CylinderTraceOrder
import HotSpots.Foundations.GraphEvolutionComparison

/-! A localized elliptic barrier for bounded mixed eigenfunctions. -/
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 400000
set_option backward.isDefEq.respectTransparency false
open MeasureTheory Set Filter
namespace HotSpots.Cylinder
open WeightedSobolev
variable {n : ℕ} {A : ℝ} {B : Set (Space n)} (hA : 0 < A) (ho : IsOpen B)
  (hb : Bornology.IsBounded B) (hc : Convex ℝ B) (hn : B.Nonempty)
  (W : Weight (domain A B))

theorem elliptic_barrier_le {ev Λ : ℝ} (hev : 0 ≤ ev) (hΛ : ev ≤ Λ)
    (u : mixedSpace hA ho hb hc hn W) (w : graph W)
    (hu : ∀ v : mixedSpace hA ho hb hc hn W,
      energy W u.val v.val = ev * inner ℝ (scalarMap W u.val) (scalarMap W v.val))
    (hub : ∀ᵐ z ∂W.measure, scalarMap W u.val z ≤ 1)
    (hw : ∀ᵐ z ∂W.measure, 0 ≤ scalarMap W w z)
    (hbarrier : ∀ v : mixedSpace hA ho hb hc hn W,
      (∀ᵐ z ∂W.measure, 0 ≤ scalarMap W v.val z) →
      (∀ᵐ z ∂W.measure, scalarMap W u.val z ≤ scalarMap W w z → scalarMap W v.val z = 0) →
      (Λ + 1) * (∫ z, scalarMap W v.val z ∂W.measure) ≤ energy W w v.val) :
    ∀ᵐ z ∂W.measure, scalarMap W u.val z ≤ scalarMap W w z := by
  letI : IsFiniteMeasure (volume.restrict (domain A B)) :=
    ⟨by simpa using (domain_bounded hb).measure_lt_top (μ := volume)⟩
  let p : mixedSpace hA ho hb hc hn W :=
    ⟨positivePart W (domain_open ho) (domain_bounded hb) (domain_convex hc)
      (domain_nonempty hA hn) (u.val - w), positive_sub_mem_mixedSpace hA ho hb hc hn W u w hw⟩
  have hp : scalarMap W p.val =ᵐ[W.measure]
      fun z => max (scalarMap W u.val z - scalarMap W w z) 0 := by
    have hh := positivePart_scalar W (domain_open ho) (domain_bounded hb)
      (domain_convex hc) (domain_nonempty hA hn) (u.val - w)
    rw [map_sub] at hh
    filter_upwards [hh, Lp.coeFn_sub (scalarMap W u.val) (scalarMap W w)] with z hz he
    simpa only [he, Pi.sub_apply] using hz
  have hp0 : ∀ᵐ z ∂W.measure, 0 ≤ scalarMap W p.val z := hp.mono fun _ h => h.symm ▸ le_max_right _ _
  have hs : ∀ᵐ z ∂W.measure,
      scalarMap W u.val z ≤ scalarMap W w z → scalarMap W p.val z = 0 := by
    filter_upwards [hp] with z hz
    intro h
    rw [hz, max_eq_right (sub_nonpos.mpr h)]
  have hInt := (Lp.memLp (scalarMap W p.val)).integrable (by norm_num)
  have hpair : inner ℝ (scalarMap W u.val) (scalarMap W p.val) ≤
      ∫ z, scalarMap W p.val z ∂W.measure := by
    rw [L2.inner_def]
    apply integral_mono_ae (L2.integrable_inner (𝕜 := ℝ) _ _) hInt
    filter_upwards [hub, hp0] with z hz hz0
    change scalarMap W p.val z * scalarMap W u.val z ≤ scalarMap W p.val z
    simpa only [mul_one] using mul_le_mul_of_nonneg_left hz hz0
  have he := hu p
  have hbarr := hbarrier p hp0 hs
  have hpp : energy W (u.val - w) p.val = energy W p.val p.val :=
    positivePart_energy_pairing W (domain_open ho) (domain_bounded hb)
      (domain_convex hc) (domain_nonempty hA hn) (u.val - w)
  have hsplit : energy W (u.val - w) p.val = energy W u.val p.val - energy W w p.val := by
    simp only [energy, map_sub, inner_sub_left]
  rw [hsplit] at hpp
  have hI0 : 0 ≤ ∫ z, scalarMap W p.val z ∂W.measure := integral_nonneg_of_ae hp0
  have hmu := mul_le_mul_of_nonneg_left hpair hev
  have hLam := mul_le_mul_of_nonneg_right hΛ hI0
  have hIz : (∫ z, scalarMap W p.val z ∂W.measure) = 0 := by
    linarith [energy_nonneg W p.val]
  have hpz := (integral_eq_zero_iff_of_nonneg_ae hp0 hInt).mp hIz
  filter_upwards [hpz, hp] with z hz hrep
  have hh : max (scalarMap W u.val z - scalarMap W w z) 0 = 0 := hrep.symm.trans hz
  exact sub_nonpos.mp ((le_max_left _ _).trans hh.le)

end HotSpots.Cylinder
