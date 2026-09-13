import HotSpots.Foundations.GaussianInteriorBarrier

/-! A global logarithmic parameter for the interior barrier, supplying its
uniform-norm derivative before composing with the physical time variable. -/
noncomputable section
set_option autoImplicit false
open MeasureTheory Set Filter Laplacian
open scoped Topology ContDiff
namespace HotSpots.EuclideanHeat

def logInteriorBarrier (d : ℕ) (θ R : ℝ) (p : ℝ × Space d) : ℝ :=
  Real.exp (-θ * R ^ 2 - (d : ℝ) / 2 * p.1 + θ * Real.exp (-p.1) * ‖p.2‖ ^ 2)

def logInteriorBarrierDerivative (d : ℕ) (θ R : ℝ) (p : ℝ × Space d) : ℝ :=
  (-(d : ℝ) / 2 - θ * Real.exp (-p.1) * ‖p.2‖ ^ 2) * logInteriorBarrier d θ R p

theorem logInteriorBarrier_contDiff (d : ℕ) (θ R : ℝ) : ContDiff ℝ ∞ (logInteriorBarrier d θ R) :=
  ((contDiff_const.sub (contDiff_const.mul contDiff_fst)).add
    ((contDiff_const.mul contDiff_fst.neg.exp).mul ((contDiff_norm_sq ℝ).comp contDiff_snd))).exp

theorem logInteriorBarrierDerivative_contDiff (d : ℕ) (θ R : ℝ) :
    ContDiff ℝ ∞ (logInteriorBarrierDerivative d θ R) :=
  (contDiff_const.sub ((contDiff_const.mul contDiff_fst.neg.exp).mul
    ((contDiff_norm_sq ℝ).comp contDiff_snd))).mul (logInteriorBarrier_contDiff d θ R)

theorem logInteriorBarrier_hasDerivAt (d : ℕ) (θ R s : ℝ) (x : Space d) :
    HasDerivAt (fun r => logInteriorBarrier d θ R (r, x))
      (logInteriorBarrierDerivative d θ R (s, x)) s := by
  have hh := (((hasDerivAt_const s (-θ * R ^ 2)).sub
    ((hasDerivAt_id s).const_mul ((d : ℝ) / 2))).add
    (((hasDerivAt_id s).neg.exp.const_mul θ).mul_const (‖x‖ ^ 2))).exp
  dsimp only [Pi.sub_apply, Pi.add_apply, Pi.neg_apply, id_eq] at hh
  convert hh using 1 <;> dsimp only [logInteriorBarrier, logInteriorBarrierDerivative] <;> first | rfl | ring

theorem logInteriorBarrier_eq (d : ℕ) (θ R : ℝ) {t : ℝ} (ht : 0 < 1 - 4 * θ * t) (x : Space d) :
    logInteriorBarrier d θ R (Real.log (1 - 4 * θ * t), x) = interiorBarrier d θ R t x := by
  unfold logInteriorBarrier interiorBarrier
  rw [Real.exp_neg, Real.exp_log ht]
  congr 1
  ring

theorem logInteriorBarrierDerivative_eq (d : ℕ) (θ R : ℝ) {t : ℝ}
    (ht : 0 < 1 - 4 * θ * t) (x : Space d) :
    (-4 * θ / (1 - 4 * θ * t)) *
      logInteriorBarrierDerivative d θ R (Real.log (1 - 4 * θ * t), x) =
        (Δ (interiorBarrier d θ R t)) x := by
  rw [interiorBarrier_laplacian, logInteriorBarrierDerivative, logInteriorBarrier_eq d θ R ht,
    Real.exp_neg, Real.exp_log ht]
  field_simp
  <;> ring

variable {d : ℕ} {D : Set (Space d)} (θ R : ℝ)

def logInteriorBarrierMap (s : ℝ) : C(closure D, ℝ) :=
  ⟨fun x => logInteriorBarrier d θ R (s, x),
    (logInteriorBarrier_contDiff d θ R).continuous.comp (continuous_const.prodMk continuous_subtype_val)⟩

def logInteriorBarrierDerivativeMap (s : ℝ) : C(closure D, ℝ) :=
  ⟨fun x => logInteriorBarrierDerivative d θ R (s, x),
    (logInteriorBarrierDerivative_contDiff d θ R).continuous.comp (continuous_const.prodMk continuous_subtype_val)⟩

variable [CompactSpace (closure D)]

theorem logInteriorBarrierMap_continuous : Continuous (logInteriorBarrierMap (D := D) θ R) := by
  apply ContinuousMap.continuous_of_continuous_uncurry
  exact (logInteriorBarrier_contDiff d θ R).continuous.comp
    (continuous_fst.prodMk (continuous_subtype_val.comp continuous_snd))

theorem logInteriorBarrierDerivativeMap_continuous : Continuous (logInteriorBarrierDerivativeMap (D := D) θ R) := by
  apply ContinuousMap.continuous_of_continuous_uncurry
  exact (logInteriorBarrierDerivative_contDiff d θ R).continuous.comp
    (continuous_fst.prodMk (continuous_subtype_val.comp continuous_snd))

theorem logInteriorBarrierMap_hasDerivAt (s : ℝ) :
    HasDerivAt (logInteriorBarrierMap (D := D) θ R) (logInteriorBarrierDerivativeMap θ R s) s :=
  CompactFunction.hasDerivAt (logInteriorBarrierDerivativeMap_continuous θ R)
    (fun r x => logInteriorBarrier_hasDerivAt d θ R r x) s

end HotSpots.EuclideanHeat
