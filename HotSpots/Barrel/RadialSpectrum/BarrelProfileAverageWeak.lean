import HotSpots.Barrel.RadialSpectrum.BarrelProfileWeakTest
import HotSpots.Barrel.Angular.ProductL2Average

/-! Averaging the local weak base derivative gives an actual H1 function
on the base, with exactly the averaged derivative and its Jensen bound. -/

noncomputable section
set_option autoImplicit false
open MeasureTheory Set Filter
open scoped ENNReal Topology ContDiff

namespace HotSpots.Barrel

variable {k p : ℕ} [NeZero p] {D : Set (Space k)} (V : WeightedSobolev.Weight D)

theorem profile_base_dominated : (volume.restrict D).prod (beta p) ≤
    (V.lower : ℝ≥0∞)⁻¹ • (V.measure.prod (beta p)) := by
  have h := Measure.prod_mono V.base_le_inverse (le_refl (beta p))
  simpa only [Measure.prod_smul_left] using h

theorem profile_base_memLp {E : Type*} [NormedAddCommGroup E] {f : Space k × ℝ → E}
    (hf : MemLp f 2 (V.measure.prod (beta p))) : MemLp f 2 ((volume.restrict D).prod (beta p)) :=
  hf.of_measure_le_smul (ENNReal.inv_ne_top.mpr V.lower_ne_zero) (profile_base_dominated V)

theorem profile_average_hasH1Gradient (hp : 0 < p) (ho : IsOpen D) (hb : Bornology.IsBounded D)
    {g B : Space k × ℝ → ℝ} {A : Space k × ℝ → Space k}
    (hg : MemLp g 2 (V.measure.prod (beta p))) (hA : MemLp A 2 (V.measure.prod (beta p)))
    (hweak : ∀ ε > 0, HasH1Gradient (Cylinder.slab ε 1 D) (fun z => g (profileCoordinates k z)) (profileGradient A B)) :
    HasH1Gradient D (ProductAverage.average (beta p) g) (ProductAverage.average (beta p) A) := by
  have hgm := profile_base_memLp V hg
  have hAm := profile_base_memLp V hA
  refine ⟨ProductAverage.average_memLp (volume.restrict D) (beta p) hgm,
    ProductAverage.average_memLp (volume.restrict D) (beta p) hAm, ?_⟩
  intro ψ hψ hc hs v
  have htl : MemLp (fun q : Space k × ℝ => fderiv ℝ ψ q.1 v) 2 ((volume.restrict D).prod (beta p)) :=
    (test_fderiv_memLp (K := D) hψ hc v).comp_measurePreserving (measurePreserving_fst (ν := beta p))
  have htr : MemLp (fun q : Space k × ℝ => ψ q.1) 2 ((volume.restrict D).prod (beta p)) :=
    (test_memLp (K := D) hψ hc).comp_measurePreserving (measurePreserving_fst (ν := beta p))
  have hleft : Integrable (fun q => g q * fderiv ℝ ψ q.1 v) ((volume.restrict D).prod (beta p)) := hgm.integrable_mul htl
  have hright : Integrable (fun q => inner ℝ (A q) v * ψ q.1) ((volume.restrict D).prod (beta p)) :=
    (hAm.inner_const v).integrable_mul htr
  have h := profile_weak_test hp ho hb hweak hψ hs v hleft hright
  rw [integral_prod _ hleft, integral_prod _ hright] at h
  simp only [integral_mul_const] at h
  have hi : (fun x => ∫ s, inner ℝ (A (x, s)) v ∂beta p) =ᵐ[volume.restrict D]
      (fun x => inner ℝ (ProductAverage.average (beta p) A x) v) := by
    filter_upwards [ProductAverage.memLp_sections (volume.restrict D) (beta p) hAm] with x hx
    calc
      _ = ∫ s, inner ℝ v (A (x, s)) ∂beta p :=
        integral_congr_ae (Eventually.of_forall fun s => real_inner_comm _ _)
      _ = inner ℝ v (∫ s, A (x, s) ∂beta p) := integral_inner (hx.integrable (by norm_num)) v
      _ = _ := real_inner_comm _ _
  have he : (∫ x in D, (∫ s, inner ℝ (A (x, s)) v ∂beta p) * ψ x) =
      ∫ x in D, inner ℝ (ProductAverage.average (beta p) A x) v * ψ x :=
    integral_congr_ae (hi.mul (EventuallyEq.rfl (f := ψ)))
  rw [he] at h
  exact h

theorem profile_average_hasH1Gradient_measure (hp : 0 < p) (ho : IsOpen D) (hb : Bornology.IsBounded D)
    (ν : Measure (Space k)) (hν : V.measure = ν)
    {g B : Space k × ℝ → ℝ} {A : Space k × ℝ → Space k}
    (hg : MemLp g 2 (ν.prod (beta p))) (hA : MemLp A 2 (ν.prod (beta p)))
    (hweak : ∀ ε > 0, HasH1Gradient (Cylinder.slab ε 1 D) (fun z => g (profileCoordinates k z)) (profileGradient A B)) :
    HasH1Gradient D (ProductAverage.average (beta p) g) (ProductAverage.average (beta p) A) := by
  subst ν
  exact profile_average_hasH1Gradient V hp ho hb hg hA hweak

end HotSpots.Barrel
