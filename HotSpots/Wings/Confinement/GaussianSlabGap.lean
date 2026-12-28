import HotSpots.Wings.Confinement.AnchoredGaussianGap
import HotSpots.Wings.Confinement.SlabZeroEntranceSections
import HotSpots.Sobolev.Cylinder.SlabIntegration
import HotSpots.Core.SpectralGap.WeightRealIntegral

/-! Fiberwise anchored Gaussian coercivity on the actual weighted slab graph.
Fubini supplies finite section energies, and transverse energy is nonnegative. -/

noncomputable section
set_option autoImplicit false
open MeasureTheory Set Filter

namespace HotSpots.Wing

open Cylinder WeightedSobolev

def slabGaussianDensity {n : ℕ} (ell s : ℝ) (r : Space n → ℝ) (z : Space (n + 1)) : ℝ :=
  Real.exp (-ell * ((coordinate n z).1 - s) ^ 2 / (2 * r (coordinate n z).2))

theorem slabGaussianDensity_point {n : ℕ} (ell s : ℝ) (r : Space n → ℝ) (x : ℝ) (y : Space n) :
    slabGaussianDensity ell s r (point n (x, y)) = Real.exp (-ell * (x - s) ^ 2 / (2 * r y)) := by
  simp only [slabGaussianDensity, coordinate_point]

theorem gaussian_slab_gap {n : ℕ} {a b s ell : ℝ} {B : Set (Space n)}
    (hab : a < b) (hs : s ≤ a) (hell : 0 < ell) (ho : IsOpen B)
    (hb : Bornology.IsBounded B) (hc : Convex ℝ B) (hn : B.Nonempty)
    (r : Space n → ℝ) (hr : ∀ y ∈ B, 0 < r y ∧ r y ≤ 1)
    (W : Weight (slab a b B))
    (hW : (fun z => (W.density z : ℝ)) =ᵐ[volume.restrict (slab a b B)] slabGaussianDensity ell s r)
    (u : graph W) (h0 : weightedSlabTrace hab ho hb hc hn false W u = 0) :
    ell * ‖scalarMap W u‖ ^ 2 ≤ energy W u u := by
  let w := slabGaussianDensity ell s r
  let f := scalarMap W u
  let G := gradientMap W u
  have hfi : IntegrableOn (fun z => w z * f z ^ 2) (slab a b B) := by
    exact (W.integrable_real_density_iff hW _).mp (Lp.memLp f).integrable_sq
  have hai : IntegrableOn (fun z => w z * axial n (G z) ^ 2) (slab a b B) := by
    exact (W.integrable_real_density_iff hW _).mp ((axial n).comp_memLp' (Lp.memLp G)).integrable_sq
  have hgi : IntegrableOn (fun z => w z * ‖G z‖ ^ 2) (slab a b B) := by
    exact (W.integrable_real_density_iff hW _).mp (Lp.memLp G).norm.integrable_sq
  have hnorm : ‖scalarMap W u‖ ^ 2 = ∫ z in slab a b B, w z * f z ^ 2 := by
    rw [BoundedWeight.l2_norm_sq_integral, W.integral_real_density hW]
    simp only [smul_eq_mul, Real.norm_eq_abs, sq_abs]
    rfl
  have henergy : energy W u u = ∫ z in slab a b B, w z * ‖G z‖ ^ 2 := by
    rw [energy_integral]
    simp only [real_inner_self_eq_norm_sq]
    exact W.integral_real_density hW _
  have hsections : ∀ᵐ y ∂volume.restrict B,
      ell * (∫ x in Ioo a b, w (point n (x, y)) * f (point n (x, y)) ^ 2) ≤
        ∫ x in Ioo a b, w (point n (x, y)) * axial n (G (point n (x, y))) ^ 2 := by
    filter_upwards [weightedSlab_zero_entrance_sections hab ho hb hc hn W u h0,
      ae_restrict_mem ho.measurableSet] with y hy hyB
    have hg := anchored_gaussian_weak_gap (sub_pos.mpr hab) (sub_nonneg.mpr hs) hell
      (hr y hyB).1 hy.1 hy.2
    have he (q : ℝ → ℝ) :
        (∫ t in Ioo 0 (b - a), anchoredDensity ell (r y) (a - s) t * q (t + a) ^ 2) =
          ∫ x in Ioo a b, w (point n (x, y)) * q x ^ 2 := by
      calc
        _ = ∫ t in Ioo 0 (b - a), w (point n (t + a, y)) * q (t + a) ^ 2 := by
          apply integral_congr_ae
          exact Eventually.of_forall fun t => by
            change Real.exp _ * _ = Real.exp _ * _
            congr 2
            simp only [coordinate_point]
            ring
        _ = _ := RealLine.integral_add_interval hab.le (fun x => w (point n (x, y)) * q x ^ 2)
    rw [he (fun x => f (point n (x, y))), he (fun x => axial n (G (point n (x, y))))] at hg
    apply le_trans _ hg
    apply mul_le_mul_of_nonneg_right
      ((le_div_iff₀ (hr y hyB).1).mpr (mul_le_of_le_one_right hell.le (hr y hyB).2))
    exact integral_nonneg fun _ => mul_nonneg (Real.exp_pos _).le (sq_nonneg _)
  rw [hnorm, henergy]
  calc
    _ ≤ ∫ z in slab a b B, w z * axial n (G z) ^ 2 := by
      rw [slab_integral_fibers hfi, slab_integral_fibers hai, ← integral_const_mul]
      exact integral_mono_ae ((slab_fiber_integral_integrable hfi).const_mul ell)
        (slab_fiber_integral_integrable hai) hsections
    _ ≤ _ := by
      apply integral_mono hai hgi
      intro z
      apply mul_le_mul_of_nonneg_left _ (Real.exp_pos _).le
      have hax := (sq_le_sq₀ (norm_nonneg _) (norm_nonneg _)).mpr (axial_norm_le n (G z))
      simpa only [Real.norm_eq_abs, sq_abs] using hax

end HotSpots.Wing
