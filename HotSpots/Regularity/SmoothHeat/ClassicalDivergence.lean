import HotSpots.Regularity.SmoothHeat.ClassicalH1Gradient
import HotSpots.Regularity.SmoothHeat.ContinuousTestSeparation

/-! Rectangular coordinate weak identities identify the continuous
classical divergence on the open domain. -/
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 800000
open MeasureTheory Set Filter
open scoped ContDiff

namespace HotSpots
variable {d : ℕ} {D : Set (Space d)} {V : Space d → Space d}

def coordinateDivergence (V : Space d → Space d) (x : Space d) : ℝ :=
  ∑ i : Fin d, fderiv ℝ (fun y => V y i) x (EuclideanSpace.single i 1)

theorem coordinate_gradient_pairing (w : Space d) (φ : Space d → ℝ) (x : Space d) :
    (∑ i : Fin d, inner ℝ (EuclideanSpace.single i 1) w *
      fderiv ℝ φ x (EuclideanSpace.single i 1)) = inner ℝ w (gradient φ x) := by
  let e := EuclideanSpace.basisFun (Fin d) ℝ
  calc
    _ = ∑ i, inner ℝ w (inner ℝ (e i) (gradient φ x) • e i) := by
      apply Finset.sum_congr rfl
      intro i _
      simp only [e, EuclideanSpace.basisFun_apply]
      have hd : inner ℝ (EuclideanSpace.single i 1) (gradient φ x) =
          fderiv ℝ φ x (EuclideanSpace.single i 1) := by
        rw [real_inner_comm, inner_gradient_left]
      rw [real_inner_smul_right, hd, real_inner_comm w (EuclideanSpace.single i 1)]
      ring
    _ = inner ℝ w (∑ i, inner ℝ (e i) (gradient φ x) • e i) := (inner_sum _ _ _).symm
    _ = _ := by rw [e.sum_repr']

theorem coordinate_component_contDiff (hV : ContDiff ℝ 1 V) (i : Fin d) :
    ContDiff ℝ 1 (fun y => V y i) :=
  (PiLp.proj (𝕜 := ℝ) 2 (fun _ : Fin d => ℝ) i).contDiff.comp hV

theorem coordinateDivergence_continuous (hV : ContDiff ℝ 1 V) : Continuous (coordinateDivergence V) := by
  apply continuous_finset_sum
  intro i hi
  exact ((coordinate_component_contDiff hV i).continuous_fderiv (by norm_num)).clm_apply continuous_const

theorem coordinateDivergence_test (hD : IsOpen D) (hb : Bornology.IsBounded D)
    (hV : ContDiff ℝ 1 V) (φ : Sobolev.Test D) :
    (∫ x in D, coordinateDivergence V x * φ x) = -(∫ x in D, inner ℝ (V x) (gradient φ x)) := by
  let e : Fin d → Space d := fun i => EuclideanSpace.single i 1
  let g := fun (i : Fin d) x => fderiv ℝ (fun y => V y i) x (e i)
  have hv (i : Fin d) := bounded_contDiff_hasH1Gradient hD hb (coordinate_component_contDiff hV i)
  have hg (i : Fin d) : MemLp (g i) 2 (volume.restrict D) := by
    have h := (hv i).2.1.inner_const (𝕜 := ℝ) (e i)
    simpa only [inner_gradient_left] using h
  have hφ := test_memLp (K := D) φ.smooth φ.compact
  have hpartial (i : Fin d) : (∫ x in D, V x i * fderiv ℝ φ x (e i)) = -(∫ x in D, g i x * φ x) := by
    simpa only [inner_gradient_left] using (hv i).2.2 φ φ.smooth φ.compact φ.supported (e i)
  have hsum : (∫ x in D, coordinateDivergence V x * φ x) = ∑ i, ∫ x in D, g i x * φ x := by
    simp only [coordinateDivergence, Finset.sum_mul]
    exact integral_finsetSum Finset.univ (fun i _ => (hg i).integrable_mul hφ)
  have hinner : (∫ x in D, inner ℝ (V x) (gradient φ x)) =
      ∑ i, ∫ x in D, V x i * fderiv ℝ φ x (e i) := by
    calc
      _ = ∫ x in D, ∑ i : Fin d, V x i * fderiv ℝ φ x (e i) := by
        apply integral_congr_ae
        exact Eventually.of_forall fun x => by
          simpa only [EuclideanSpace.inner_single_left, map_one, one_mul, e] using
            (coordinate_gradient_pairing (V x) φ x).symm
      _ = _ := integral_finsetSum Finset.univ (fun i _ =>
        (hv i).1.integrable_mul (test_fderiv_memLp φ.smooth φ.compact (e i)))
  rw [hinner]
  simp only [hpartial, Finset.sum_neg_distrib, neg_neg]
  exact hsum

theorem coordinateDivergence_eq_neg (hD : IsOpen D) (hb : Bornology.IsBounded D)
    (hV : ContDiff ℝ 1 V) {f : Space d → ℝ} (hf : Continuous f)
    (he : ∀ φ : Sobolev.Test D, (∫ x in D, inner ℝ (V x) (gradient φ x)) = ∫ x in D, f x * φ x) :
    ∀ x ∈ D, coordinateDivergence V x = -f x := by
  have hdiv := coordinateDivergence_continuous hV
  have hdm := bounded_continuous_memLp hD hb hdiv.continuousOn
  have hfm := bounded_continuous_memLp hD hb hf.continuousOn
  have hz : EqOn (fun x => coordinateDivergence V x + f x) (fun _ => 0) D := by
    apply continuous_zero_of_test_integrals hD (hdm.add hfm) (hdiv.add hf).continuousOn
    intro φ
    have hφ := test_memLp (K := D) φ.smooth φ.compact
    change (∫ x in D, (coordinateDivergence V x + f x) * φ x) = 0
    simp only [add_mul]
    have hsumEq : (∫ x in D, coordinateDivergence V x * φ x + f x * φ x) =
        (∫ x in D, coordinateDivergence V x * φ x) + (∫ x in D, f x * φ x) := by
      simpa only [Pi.mul_apply] using!
        (integral_add (hdm.integrable_mul hφ) (hfm.integrable_mul hφ))
    rw [hsumEq, coordinateDivergence_test hD hb hV φ, he φ]
    ring
  intro x hx
  exact eq_neg_of_add_eq_zero_left (hz hx)

end HotSpots
