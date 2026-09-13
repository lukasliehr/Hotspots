import HotSpots.Foundations.TransportCommutator
import HotSpots.Foundations.CylinderTransverseDerivative
import Mathlib.Analysis.Normed.Module.FiniteDimension

noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 1000000
open MeasureTheory Set Filter Metric
open scoped Topology NNReal

namespace HotSpots.WeakTransport

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

def ballProjection (R : ℝ) (x : E) : E :=
  if ‖x‖ ≤ R then x else (R / ‖x‖) • x

theorem ballProjection_of_mem {R : ℝ} {x : E} (hx : ‖x‖ ≤ R) :
    ballProjection R x = x := by simp [ballProjection, hx]

theorem ballProjection_norm_le {R : ℝ} (hR : 0 ≤ R) (x : E) :
    ‖ballProjection R x‖ ≤ R := by
  by_cases hx : ‖x‖ ≤ R
  · simpa only [ballProjection, if_pos hx] using hx
  · have hx0 : 0 < ‖x‖ := lt_of_le_of_lt hR (lt_of_not_ge hx)
    simp only [ballProjection, if_neg hx, norm_smul, Real.norm_eq_abs,
      abs_of_nonneg (div_nonneg hR hx0.le), div_mul_cancel₀ R hx0.ne']
    exact le_rfl

theorem ballProjection_dist_le_inside_outside {R : ℝ} (hR : 0 ≤ R) {x y : E}
    (hx : ‖x‖ ≤ R) (hy : ¬ ‖y‖ ≤ R) :
    dist (ballProjection R x) (ballProjection R y) ≤ dist x y := by
  rw [dist_eq_norm, dist_eq_norm, ballProjection_of_mem hx, ballProjection, if_neg hy]
  have hy0 : 0 < ‖y‖ := lt_of_le_of_lt hR (lt_of_not_ge hy)
  have hi : inner ℝ x y ≤ ‖x‖ * ‖y‖ := real_inner_le_norm x y
  have hsq1 := norm_sub_sq_real x ((R / ‖y‖) • y)
  have hsq2 := norm_sub_sq_real x y
  rw [real_inner_smul_right, norm_smul, Real.norm_eq_abs,
    abs_of_nonneg (div_nonneg hR hy0.le), div_mul_cancel₀ R hy0.ne'] at hsq1
  have hprod : inner ℝ x y / ‖y‖ ≤ R := by
    apply (div_le_iff₀ hy0).2
    exact hi.trans (mul_le_mul_of_nonneg_right hx (norm_nonneg y))
  have hsquare : ‖x - (R / ‖y‖) • y‖ ^ 2 ≤ ‖x - y‖ ^ 2 := by
    rw [hsq1, hsq2]
    have hYR : 0 ≤ ‖y‖ - R := sub_nonneg.mpr (le_of_not_ge hy)
    have hbracket : 0 ≤ ‖y‖ + R - 2 * (inner ℝ x y / ‖y‖) := by linarith
    have hp := mul_nonneg hYR hbracket
    field_simp [hy0.ne'] at hp ⊢
    nlinarith
  nlinarith [norm_nonneg (x - (R / ‖y‖) • y), norm_nonneg (x - y)]

theorem ballProjection_dist_le {R : ℝ} (hR : 0 ≤ R) (x y : E) :
    dist (ballProjection R x) (ballProjection R y) ≤ dist x y := by
  by_cases hx : ‖x‖ ≤ R
  · by_cases hy : ‖y‖ ≤ R
    · rw [ballProjection_of_mem hx, ballProjection_of_mem hy]
    · exact ballProjection_dist_le_inside_outside hR hx hy
  · by_cases hy : ‖y‖ ≤ R
    · have h := ballProjection_dist_le_inside_outside hR hy hx
      simpa only [dist_comm] using h
    · have hx0 : 0 < ‖x‖ := lt_of_le_of_lt hR (lt_of_not_ge hx)
      have hy0 : 0 < ‖y‖ := lt_of_le_of_lt hR (lt_of_not_ge hy)
      rw [dist_eq_norm, dist_eq_norm]
      rw [ballProjection, if_neg hx]
      change ‖(R / ‖x‖) • x - ballProjection R y‖ ≤ ‖x - y‖
      rw [ballProjection, if_neg hy]
      have hi : inner ℝ x y ≤ ‖x‖ * ‖y‖ := real_inner_le_norm x y
      have hsq1 := norm_sub_sq_real ((R / ‖x‖) • x) ((R / ‖y‖) • y)
      have hsq2 := norm_sub_sq_real x y
      rw [real_inner_smul_left, real_inner_smul_right, norm_smul, norm_smul,
        Real.norm_eq_abs, abs_of_nonneg (div_nonneg hR hx0.le),
        Real.norm_of_nonneg (div_nonneg hR hy0.le), div_mul_cancel₀ R hx0.ne',
        div_mul_cancel₀ R hy0.ne'] at hsq1
      have hsquare : ‖(R / ‖x‖) • x - (R / ‖y‖) • y‖ ^ 2 ≤ ‖x - y‖ ^ 2 := by
        rw [hsq1, hsq2]
        have hxyR : 0 ≤ ‖x‖ * ‖y‖ - R ^ 2 := by nlinarith [le_of_not_ge hx, le_of_not_ge hy]
        have hcos : inner ℝ x y ≤ ‖x‖ * ‖y‖ := hi
        have hp := mul_nonneg hxyR (sub_nonneg.mpr hcos)
        field_simp [hx0.ne', hy0.ne'] at hp ⊢
        nlinarith [sq_nonneg (‖x‖ - ‖y‖)]
      nlinarith [norm_nonneg ((R / ‖x‖) • x - (R / ‖y‖) • y), norm_nonneg (x - y)]

theorem ballProjection_lipschitz {R : ℝ} (hR : 0 ≤ R) :
    LipschitzWith 1 (ballProjection R : E → E) := by
  apply LipschitzWith.of_dist_le_mul
  intro x y
  simpa only [NNReal.coe_one, one_mul] using ballProjection_dist_le hR x y

def ballExtend (R : ℝ) (b : E → E) (x : E) : E :=
  b (ballProjection R x)

theorem ballExtend_of_mem {R : ℝ} {b : E → E} {x : E} (hx : ‖x‖ ≤ R) :
    ballExtend R b x = b x := by
  simp only [ballExtend, ballProjection_of_mem hx]

theorem ballExtend_lipschitz {R : ℝ} {K : ℝ≥0} {b : E → E}
    (hR : 0 ≤ R) (hb : LipschitzOnWith K b (closedBall 0 R)) :
    LipschitzWith K (ballExtend R b) := by
  apply LipschitzWith.of_dist_le_mul
  intro x y
  have hx : ballProjection R x ∈ closedBall (0 : E) R := by
    simpa only [mem_closedBall, dist_zero_right] using ballProjection_norm_le hR x
  have hy : ballProjection R y ∈ closedBall (0 : E) R := by
    simpa only [mem_closedBall, dist_zero_right] using ballProjection_norm_le hR y
  calc
    dist (ballExtend R b x) (ballExtend R b y) ≤
        (K : ℝ) * dist (ballProjection R x) (ballProjection R y) := by
      simpa only [dist_eq_norm, ballExtend] using hb.norm_sub_le hx hy
    _ ≤ (K : ℝ) * dist x y :=
      mul_le_mul_of_nonneg_left (ballProjection_dist_le hR x y) K.coe_nonneg

def ballFieldBound (R K : ℝ≥0) (b : E → E) : ℝ≥0 :=
  ‖b 0‖₊ + K * R

theorem ballExtend_norm_le {R K : ℝ≥0} {b : E → E}
    (hb : LipschitzOnWith K b (closedBall 0 (R : ℝ))) (x : E) :
    ‖ballExtend (R : ℝ) b x‖ ≤ ballFieldBound R K b := by
  have hx : ballProjection (R : ℝ) x ∈ closedBall (0 : E) (R : ℝ) := by
    simpa only [mem_closedBall, dist_zero_right] using
      ballProjection_norm_le R.coe_nonneg x
  have h0 : (0 : E) ∈ closedBall (0 : E) (R : ℝ) := by simp
  have hdist : ‖b (ballProjection (R : ℝ) x) - b 0‖ ≤
      (K : ℝ) * dist (ballProjection (R : ℝ) x) 0 := by
    simpa only [dist_eq_norm] using hb.norm_sub_le hx h0
  calc
    ‖ballExtend (R : ℝ) b x‖ =
        ‖(b (ballProjection (R : ℝ) x) - b 0) + b 0‖ := by
          simp only [ballExtend, sub_add_cancel]
    _ ≤ ‖b (ballProjection (R : ℝ) x) - b 0‖ + ‖b 0‖ := norm_add_le _ _
    _ ≤ (K : ℝ) * dist (ballProjection (R : ℝ) x) 0 + ‖b 0‖ :=
      add_le_add hdist le_rfl
    _ ≤ (K : ℝ) * (R : ℝ) + ‖b 0‖ := by
      gcongr
      simpa only [dist_zero_right] using ballProjection_norm_le R.coe_nonneg x
    _ = (ballFieldBound R K b : ℝ) := by
      simp only [ballFieldBound, NNReal.coe_add, coe_nnnorm, NNReal.coe_mul]
      ring

theorem ballExtend_radial_nonneg {R : ℝ} {b : E → E} (hR : 0 < R)
    (hrad : ∀ y ∈ closedBall (0 : E) R, 0 ≤ inner ℝ y (b y)) (x : E) :
    0 ≤ inner ℝ x (ballExtend R b x) := by
  have hP : ballProjection R x ∈ closedBall (0 : E) R := by
    simpa only [mem_closedBall, dist_zero_right] using
      ballProjection_norm_le hR.le x
  by_cases hx : ‖x‖ ≤ R
  · simpa only [ballExtend_of_mem hx] using hrad x (by simpa [mem_closedBall] using hx)
  · have hx0 : 0 < ‖x‖ := hR.trans (lt_of_not_ge hx)
    have hc : 0 < R / ‖x‖ := div_pos hR hx0
    have hs := hrad (ballProjection R x) hP
    rw [ballProjection, if_neg hx, real_inner_smul_left] at hs
    simp only [ballExtend, ballProjection, if_neg hx]
    nlinarith

variable [CompleteSpace E]

noncomputable def ballBackwardFlow {R K : ℝ≥0} {b : E → E}
    (hb : LipschitzOnWith K b (closedBall 0 (R : ℝ)))
    {T : ℝ} (hT : 0 ≤ T) :
    BoundedFiniteFlow (fun x => -ballExtend (R : ℝ) b x) K (ballFieldBound R K b) T :=
  boundedFiniteFlow (ballExtend_lipschitz R.coe_nonneg hb).neg
    (fun x => by simpa only [Pi.neg_apply, norm_neg] using ballExtend_norm_le hb x) hT

theorem ballBackwardFlow_norm_sq_antitone {R K : ℝ≥0} {b : E → E}
    (hR : 0 < (R : ℝ)) (hb : LipschitzOnWith K b (closedBall 0 (R : ℝ)))
    (hrad : ∀ x ∈ closedBall (0 : E) (R : ℝ), 0 ≤ inner ℝ x (b x))
    {T : ℝ} (hT : 0 ≤ T) (y : E) :
    AntitoneOn (fun t => ‖(ballBackwardFlow hb hT).toFun t y‖ ^ 2) (Icc 0 T) := by
  let G := ballBackwardFlow hb hT
  have hsq (t : ℝ) (ht : t ∈ Icc (0 : ℝ) T) :
      HasDerivWithinAt (fun s => ‖G.toFun s y‖ ^ 2)
        (2 * inner ℝ (G.toFun t y) (-ballExtend (R : ℝ) b (G.toFun t y)))
        (Icc 0 T) t :=
    (G.hasDeriv y t ht).norm_sq
  apply antitoneOn_of_hasDerivWithinAt_nonpos (convex_Icc 0 T)
    (HasDerivWithinAt.continuousOn hsq)
  · intro t ht
    exact (hsq t (interior_subset ht)).mono interior_subset
  · intro t ht
    have hr := ballExtend_radial_nonneg hR hrad (G.toFun t y)
    rw [inner_neg_right]
    nlinarith

theorem ballBackwardFlow_norm_le_initial {R K : ℝ≥0} {b : E → E}
    (hR : 0 < (R : ℝ)) (hb : LipschitzOnWith K b (closedBall 0 (R : ℝ)))
    (hrad : ∀ x ∈ closedBall (0 : E) (R : ℝ), 0 ≤ inner ℝ x (b x))
    {T : ℝ} (hT : 0 ≤ T) (y : E) {t : ℝ} (ht : t ∈ Icc 0 T) :
    ‖(ballBackwardFlow hb hT).toFun t y‖ ≤ ‖y‖ := by
  let G := ballBackwardFlow hb hT
  have hanti := ballBackwardFlow_norm_sq_antitone hR hb hrad hT y
  have hsquare := hanti (left_mem_Icc.mpr hT) ht ht.1
  change ‖(ballBackwardFlow hb hT).toFun t y‖ ^ 2 ≤
      ‖(ballBackwardFlow hb hT).toFun 0 y‖ ^ 2 at hsquare
  rw [(ballBackwardFlow hb hT).initial] at hsquare
  nlinarith [norm_nonneg (G.toFun t y), norm_nonneg y]

theorem ballBackwardFlow_maps_closedBall {R K : ℝ≥0} {b : E → E}
    (hR : 0 < (R : ℝ)) (hb : LipschitzOnWith K b (closedBall 0 (R : ℝ)))
    (hrad : ∀ x ∈ closedBall (0 : E) (R : ℝ), 0 ≤ inner ℝ x (b x))
    {T : ℝ} (hT : 0 ≤ T) {t : ℝ} (ht : t ∈ Icc 0 T) :
    MapsTo ((ballBackwardFlow hb hT).toFun t)
      (closedBall (0 : E) (R : ℝ)) (closedBall (0 : E) (R : ℝ)) := by
  intro y hy
  rw [mem_closedBall, dist_zero_right] at hy ⊢
  exact (ballBackwardFlow_norm_le_initial hR hb hrad hT y ht).trans hy

theorem ballBackwardFlow_maps_ball {R K : ℝ≥0} {b : E → E}
    (hR : 0 < (R : ℝ)) (hb : LipschitzOnWith K b (closedBall 0 (R : ℝ)))
    (hrad : ∀ x ∈ closedBall (0 : E) (R : ℝ), 0 ≤ inner ℝ x (b x))
    {T : ℝ} (hT : 0 ≤ T) {t : ℝ} (ht : t ∈ Icc 0 T) :
    MapsTo ((ballBackwardFlow hb hT).toFun t)
      (ball (0 : E) (R : ℝ)) (ball (0 : E) (R : ℝ)) := by
  intro y hy
  rw [mem_ball, dist_zero_right] at hy ⊢
  exact (ballBackwardFlow_norm_le_initial hR hb hrad hT y ht).trans_lt hy

theorem ballBackwardFlow_hasDeriv_original {R K : ℝ≥0} {b : E → E}
    (hR : 0 < (R : ℝ)) (hb : LipschitzOnWith K b (closedBall 0 (R : ℝ)))
    (hrad : ∀ x ∈ closedBall (0 : E) (R : ℝ), 0 ≤ inner ℝ x (b x))
    {T : ℝ} (hT : 0 ≤ T) {y : E} (hy : y ∈ closedBall 0 (R : ℝ))
    {t : ℝ} (ht : t ∈ Icc 0 T) :
    HasDerivWithinAt (fun s => (ballBackwardFlow hb hT).toFun s y)
      (-b ((ballBackwardFlow hb hT).toFun t y)) (Icc 0 T) t := by
  have hmem := ballBackwardFlow_maps_closedBall hR hb hrad hT ht hy
  have hnorm : ‖(ballBackwardFlow hb hT).toFun t y‖ ≤ (R : ℝ) := by
    simpa only [mem_closedBall, dist_zero_right] using hmem
  simpa only [ballExtend_of_mem hnorm] using
    (ballBackwardFlow hb hT).hasDeriv y t ht

section Characteristics

open HotSpots.Cylinder

def closedBallCylinder (n : ℕ) (L R : ℝ) : Set (Space (n + 1)) :=
  coordinate n ⁻¹' (Icc 0 L ×ˢ closedBall (0 : Space n) R)

@[simp] theorem mem_closedBallCylinder {n : ℕ} {L R : ℝ} {x : Space (n + 1)} :
    x ∈ closedBallCylinder n L R ↔
      axial n x ∈ Icc 0 L ∧ transverse n x ∈ closedBall (0 : Space n) R := Iff.rfl

theorem domain_subset_closedBallCylinder {n : ℕ} {L R : ℝ} :
    Cylinder.domain L (ball (0 : Space n) R) ⊆ closedBallCylinder n L R := by
  intro x hx
  exact ⟨Ioo_subset_Icc_self hx.1, ball_subset_closedBall hx.2⟩

theorem closure_domain_ball {n : ℕ} {L R : ℝ} (hL : 0 < L) (hR : 0 < R) :
    closure (Cylinder.domain L (ball (0 : Space n) R)) = closedBallCylinder n L R := by
  change closure ((coordinate n).toHomeomorph ⁻¹' (Ioo 0 L ×ˢ ball (0 : Space n) R)) =
    (coordinate n).toHomeomorph ⁻¹' (Icc 0 L ×ˢ closedBall (0 : Space n) R)
  rw [← (coordinate n).toHomeomorph.preimage_closure, closure_prod_eq,
    closure_Ioo hL.ne, closure_ball (0 : Space n) hR.ne']

def characteristicTime (m z : ℝ) : ℝ := z ^ 2 / (2 * m ^ 2)

theorem characteristicTime_nonneg (m z : ℝ) : 0 ≤ characteristicTime m z := by
  unfold characteristicTime
  positivity

theorem characteristicTime_le {m L z : ℝ} (hz : z ∈ Icc 0 L) :
    characteristicTime m z ≤ characteristicTime m L := by
  unfold characteristicTime
  by_cases hm : m = 0
  · simp [hm]
  · apply div_le_div_of_nonneg_right _ (by positivity : 0 ≤ 2 * m ^ 2)
    nlinarith [hz.1, hz.2]

theorem characteristicTime_dist_le {m L z w : ℝ} (hm : 0 < m)
    (hz : z ∈ Icc 0 L) (hw : w ∈ Icc 0 L) :
    |characteristicTime m z - characteristicTime m w| ≤
      (L / m ^ 2) * |z - w| := by
  have hm2 : 0 < m ^ 2 := sq_pos_of_pos hm
  have hsum : 0 ≤ z + w := by linarith [hz.1, hw.1]
  have hsumL : z + w ≤ 2 * L := by linarith [hz.2, hw.2]
  rw [characteristicTime, characteristicTime, ← sub_div, sq_sub_sq,
    abs_div, abs_mul, abs_of_pos (mul_pos (by norm_num) hm2), abs_of_nonneg hsum]
  field_simp [hm.ne']
  nlinarith [abs_nonneg (z - w)]

theorem characteristicTime_hasDerivAt {m z : ℝ} (hm : m ≠ 0) :
    HasDerivAt (characteristicTime m) (z / m ^ 2) z := by
  have hsq : HasDerivAt (fun x : ℝ => x ^ 2) (2 * z) z := by
    convert (hasDerivAt_id z).pow 2 using 1
    all_goals try rfl
    norm_num
  have hdiv := hsq.div_const (2 * m ^ 2)
  unfold characteristicTime
  change HasDerivAt (fun u : ℝ => u ^ 2 / (2 * m ^ 2)) (z / m ^ 2) z
  have heq : (2 * z) / (2 * m ^ 2) = z / m ^ 2 := by field_simp [hm]
  rwa [← heq]

def characteristicField (n : ℕ) (m : ℝ) (b : Space n → Space n)
    (x : Space (n + 1)) : Space (n + 1) :=
  point n (1, (axial n x / m ^ 2) • b (transverse n x))

def characteristicFieldLip (L m K M : ℝ≥0) : ℝ≥0 :=
  (L * K + M) / (m ^ 2)

theorem point_zero_norm (n : ℕ) (v : Space n) :
    ‖point n ((0 : ℝ), v)‖ = ‖v‖ := by
  have h := norm_sq_split n (point n ((0 : ℝ), v))
  simp only [coordinate_point, norm_zero, zero_pow (by decide : 2 ≠ 0), zero_add] at h
  nlinarith [norm_nonneg (point n ((0 : ℝ), v)), norm_nonneg v]

theorem characteristicField_lipschitzOn {n : ℕ} {R L m K : ℝ≥0}
    {b : Space n → Space n} (hm : 0 < (m : ℝ))
    (hb : LipschitzOnWith K b (closedBall 0 (R : ℝ))) :
    LipschitzOnWith (characteristicFieldLip L m K (ballFieldBound R K b))
      (characteristicField n (m : ℝ) b) (Cylinder.domain (L : ℝ) (ball 0 (R : ℝ))) := by
  apply LipschitzOnWith.of_dist_le_mul
  intro x hx y hy
  have hxc : transverse n x ∈ closedBall (0 : Space n) (R : ℝ) :=
    ball_subset_closedBall hx.2
  have hyc : transverse n y ∈ closedBall (0 : Space n) (R : ℝ) :=
    ball_subset_closedBall hy.2
  have hbxy := hb.norm_sub_le hxc hyc
  have hby := ballExtend_norm_le hb (transverse n y)
  rw [ballExtend_of_mem (by simpa only [mem_closedBall, dist_zero_right] using hyc)] at hby
  have hax : |axial n x| ≤ (L : ℝ) := by
    have hxax : axial n x ∈ Ioo (0 : ℝ) (L : ℝ) := hx.1
    rw [abs_of_pos hxax.1]
    exact hxax.2.le
  have haxdist : |axial n x - axial n y| ≤ dist x y := by
    have h := axial_norm_le n (x - y)
    rw [map_sub, Real.norm_eq_abs] at h
    simpa only [dist_eq_norm] using h
  have htrdist : dist (transverse n x) (transverse n y) ≤ dist x y := by
    have h := transverse_norm_le n (x - y)
    rw [map_sub] at h
    simpa only [dist_eq_norm] using h
  have hbxy' : ‖b (transverse n x) - b (transverse n y)‖ ≤
      (K : ℝ) * dist x y := by
    calc
      _ ≤ (K : ℝ) * dist (transverse n x) (transverse n y) := by
        simpa only [dist_eq_norm] using hbxy
      _ ≤ (K : ℝ) * dist x y := mul_le_mul_of_nonneg_left htrdist K.coe_nonneg
  have hv :
      ‖(axial n x / (m : ℝ) ^ 2) • b (transverse n x) -
          (axial n y / (m : ℝ) ^ 2) • b (transverse n y)‖ ≤
        ((L : ℝ) * (K : ℝ) + (ballFieldBound R K b : ℝ)) /
          (m : ℝ) ^ 2 * dist x y := by
    calc
      _ = ‖(axial n x / (m : ℝ) ^ 2) •
              (b (transverse n x) - b (transverse n y)) +
            ((axial n x - axial n y) / (m : ℝ) ^ 2) • b (transverse n y)‖ := by
          congr 1
          module
      _ ≤ ‖(axial n x / (m : ℝ) ^ 2) •
              (b (transverse n x) - b (transverse n y))‖ +
            ‖((axial n x - axial n y) / (m : ℝ) ^ 2) • b (transverse n y)‖ :=
          norm_add_le _ _
      _ = |axial n x| / (m : ℝ) ^ 2 *
              ‖b (transverse n x) - b (transverse n y)‖ +
            |axial n x - axial n y| / (m : ℝ) ^ 2 * ‖b (transverse n y)‖ := by
          simp only [norm_smul, Real.norm_eq_abs, abs_div,
            abs_of_nonneg (sq_nonneg (m : ℝ))]
      _ ≤ (L : ℝ) / (m : ℝ) ^ 2 * ((K : ℝ) * dist x y) +
            dist x y / (m : ℝ) ^ 2 * (ballFieldBound R K b : ℝ) := by
          gcongr
      _ = ((L : ℝ) * (K : ℝ) + (ballFieldBound R K b : ℝ)) /
            (m : ℝ) ^ 2 * dist x y := by ring
  have hfield :
      characteristicField n (m : ℝ) b x - characteristicField n (m : ℝ) b y =
        point n (0,
          (axial n x / (m : ℝ) ^ 2) • b (transverse n x) -
          (axial n y / (m : ℝ) ^ 2) • b (transverse n y)) := by
    apply (coordinate n).injective
    simp only [map_sub, characteristicField, coordinate_point]
    apply Prod.ext <;> simp
  rw [dist_eq_norm, hfield, point_zero_norm]
  simpa only [characteristicFieldLip, NNReal.coe_div, NNReal.coe_add, NNReal.coe_mul,
    NNReal.coe_pow] using hv

noncomputable def characteristicFlow {n : ℕ} {R K : ℝ≥0}
    {b : Space n → Space n} (hb : LipschitzOnWith K b (closedBall 0 (R : ℝ)))
    (m L : ℝ) :
    BoundedFiniteFlow (fun x => -ballExtend (R : ℝ) b x) K (ballFieldBound R K b)
      (characteristicTime m L) :=
  ballBackwardFlow hb (characteristicTime_nonneg m L)

noncomputable def characteristicProfile {n : ℕ} {R K : ℝ≥0}
    {b : Space n → Space n} (hb : LipschitzOnWith K b (closedBall 0 (R : ℝ)))
    (m L : ℝ) (q : Space n → ℝ) (x : Space (n + 1)) : ℝ :=
  q ((characteristicFlow hb m L).toFun
    (characteristicTime m (axial n x)) (transverse n x))

noncomputable def backwardCharacteristicCurve {n : ℕ} {R K : ℝ≥0}
    {b : Space n → Space n} (hb : LipschitzOnWith K b (closedBall 0 (R : ℝ)))
    (m L z₀ : ℝ) (y₀ : Space n) (t : ℝ) : Space (n + 1) :=
  point n (t, (characteristicFlow hb m L).toFun
    (characteristicTime m z₀ - characteristicTime m t) y₀)

@[simp] theorem backwardCharacteristicCurve_axial {n : ℕ} {R K : ℝ≥0}
    {b : Space n → Space n} (hb : LipschitzOnWith K b (closedBall 0 (R : ℝ)))
    (m L z₀ : ℝ) (y₀ : Space n) (t : ℝ) :
    axial n (backwardCharacteristicCurve hb m L z₀ y₀ t) = t := by
  simp only [backwardCharacteristicCurve, axial_apply, point_head]

@[simp] theorem backwardCharacteristicCurve_transverse {n : ℕ} {R K : ℝ≥0}
    {b : Space n → Space n} (hb : LipschitzOnWith K b (closedBall 0 (R : ℝ)))
    (m L z₀ : ℝ) (y₀ : Space n) (t : ℝ) :
    transverse n (backwardCharacteristicCurve hb m L z₀ y₀ t) =
      (characteristicFlow hb m L).toFun
        (characteristicTime m z₀ - characteristicTime m t) y₀ := by
  change (coordinate n (point n (_, _))).2 = _
  rw [coordinate_point]

theorem backwardCharacteristicCurve_terminal {n : ℕ} {R K : ℝ≥0}
    {b : Space n → Space n} (hb : LipschitzOnWith K b (closedBall 0 (R : ℝ)))
    (m L z₀ : ℝ) (y₀ : Space n) :
    backwardCharacteristicCurve hb m L z₀ y₀ z₀ = point n (z₀, y₀) := by
  unfold backwardCharacteristicCurve
  rw [sub_self, (characteristicFlow hb m L).initial]

theorem backwardCharacteristicCurve_time_mem {m L ε z₀ t : ℝ} (_hm : 0 < m)
    (hz₀ : z₀ ∈ Icc 0 L) (hε : 0 ≤ ε) (ht : t ∈ Icc ε z₀) :
    characteristicTime m z₀ - characteristicTime m t ∈
      Icc 0 (characteristicTime m L) := by
  have ht0 : 0 ≤ t := hε.trans ht.1
  have htL : t ≤ L := ht.2.trans hz₀.2
  constructor
  · exact sub_nonneg.mpr (characteristicTime_le (m := m) ⟨ht0, ht.2⟩)
  · have hzL := characteristicTime_le (m := m) hz₀
    have htN := characteristicTime_nonneg m t
    linarith

theorem backwardCharacteristicCurve_hasDerivWithinAt {n : ℕ} {R K : ℝ≥0}
    {m : ℝ≥0} {b : Space n → Space n} (hR : 0 < (R : ℝ)) (hm : 0 < (m : ℝ))
    (hb : LipschitzOnWith K b (closedBall 0 (R : ℝ)))
    (hrad : ∀ x ∈ closedBall (0 : Space n) (R : ℝ), 0 ≤ inner ℝ x (b x))
    {L ε z₀ t : ℝ} {y₀ : Space n} (hz₀ : z₀ ∈ Icc 0 L) (hε : 0 ≤ ε)
    (hy₀ : y₀ ∈ closedBall (0 : Space n) (R : ℝ)) (ht : t ∈ Icc ε z₀) :
    HasDerivWithinAt (backwardCharacteristicCurve hb (m : ℝ) L z₀ y₀)
      (characteristicField n (m : ℝ) b
        (backwardCharacteristicCurve hb (m : ℝ) L z₀ y₀ t)) (Icc ε z₀) t := by
  let G := characteristicFlow hb (m : ℝ) L
  let s : ℝ → ℝ := fun u => characteristicTime (m : ℝ) z₀ - characteristicTime (m : ℝ) u
  have hsmap : MapsTo s (Icc ε z₀) (Icc 0 (characteristicTime (m : ℝ) L)) := by
    intro u hu
    exact backwardCharacteristicCurve_time_mem hm hz₀ hε hu
  have hst := hsmap ht
  have hsder : HasDerivWithinAt s (-t / (m : ℝ) ^ 2) (Icc ε z₀) t := by
    have h := (hasDerivAt_const t (characteristicTime (m : ℝ) z₀)).sub
      (characteristicTime_hasDerivAt hm.ne')
    change HasDerivAt s (0 - t / (m : ℝ) ^ 2) t at h
    have hw : HasDerivWithinAt s (-(t / (m : ℝ) ^ 2)) (Icc ε z₀) t := by
      simpa only [zero_sub] using h.hasDerivWithinAt
    simpa only [neg_div] using hw
  have hyflow : G.toFun (s t) y₀ ∈ closedBall (0 : Space n) (R : ℝ) :=
    ballBackwardFlow_maps_closedBall hR hb hrad (characteristicTime_nonneg _ _) hst hy₀
  have hGder : HasDerivWithinAt (fun u => G.toFun (s u) y₀)
      ((-t / (m : ℝ) ^ 2) • (-b (G.toFun (s t) y₀))) (Icc ε z₀) t := by
    exact (ballBackwardFlow_hasDeriv_original hR hb hrad (characteristicTime_nonneg _ _)
      hy₀ hst).scomp t hsder hsmap
  have hGder' : HasDerivWithinAt (fun u => G.toFun (s u) y₀)
      ((t / (m : ℝ) ^ 2) • b (G.toFun (s t) y₀)) (Icc ε z₀) t := by
    simpa only [neg_div, neg_smul, smul_neg, neg_neg] using hGder
  have hpair : HasDerivWithinAt (fun u => (u, G.toFun (s u) y₀))
      ((1 : ℝ), (t / (m : ℝ) ^ 2) • b (G.toFun (s t) y₀)) (Icc ε z₀) t := by
    have hid : HasDerivWithinAt (fun u : ℝ => u) 1 (Icc ε z₀) t :=
      (hasDerivAt_id t).hasDerivWithinAt
    exact hid.prodMk hGder'
  have hp := (point n).hasFDerivAt.comp_hasDerivWithinAt t hpair
  rw [characteristicField, backwardCharacteristicCurve_axial,
    backwardCharacteristicCurve_transverse]
  change HasDerivWithinAt
    (fun u => point n (u, G.toFun (s u) y₀))
    (point n (1, (t / (m : ℝ) ^ 2) • b (G.toFun (s t) y₀))) (Icc ε z₀) t
  exact hp

theorem backwardCharacteristicCurve_maps_domain {n : ℕ} {R K m : ℝ≥0}
    {b : Space n → Space n} (hR : 0 < (R : ℝ)) (hm : 0 < (m : ℝ))
    (hb : LipschitzOnWith K b (closedBall 0 (R : ℝ)))
    (hrad : ∀ x ∈ closedBall (0 : Space n) (R : ℝ), 0 ≤ inner ℝ x (b x))
    {L ε z₀ : ℝ} (hz₀ : z₀ ∈ Ioo 0 L) (hε : 0 < ε) (_hεz : ε ≤ z₀)
    {y₀ : Space n} (hy₀ : y₀ ∈ ball (0 : Space n) (R : ℝ)) :
    MapsTo (backwardCharacteristicCurve hb (m : ℝ) L z₀ y₀) (Icc ε z₀)
      (Cylinder.domain L (ball (0 : Space n) (R : ℝ))) := by
  intro t ht
  have htime := backwardCharacteristicCurve_time_mem hm
    (show z₀ ∈ Icc (0 : ℝ) L from Ioo_subset_Icc_self hz₀) hε.le ht
  change t ∈ Ioo (0 : ℝ) L ∧
    (characteristicFlow hb (m : ℝ) L).toFun
      (characteristicTime (m : ℝ) z₀ - characteristicTime (m : ℝ) t) y₀ ∈
        ball (0 : Space n) (R : ℝ)
  constructor
  · exact ⟨hε.trans_le ht.1, ht.2.trans_lt hz₀.2⟩
  · exact ballBackwardFlow_maps_ball hR hb hrad (characteristicTime_nonneg _ _) htime hy₀

theorem characteristic_value_eq_epsilon {n : ℕ} {R L m K LF : ℝ≥0}
    {b : Space n → Space n} {F : Space (n + 1) → ℝ}
    (hR : 0 < (R : ℝ)) (hm : 0 < (m : ℝ))
    (hb : LipschitzOnWith K b (closedBall 0 (R : ℝ)))
    (hrad : ∀ x ∈ closedBall (0 : Space n) (R : ℝ), 0 ≤ inner ℝ x (b x))
    (hF : LipschitzOnWith LF F (closedBallCylinder n (L : ℝ) (R : ℝ)))
    (htransport : ∀ᵐ x ∂volume.restrict (Cylinder.domain (L : ℝ) (ball 0 (R : ℝ))),
      inner ℝ (characteristicField n (m : ℝ) b x) (gradient F x) = 0)
    {z₀ ε : ℝ} (hz₀ : z₀ ∈ Ioo 0 (L : ℝ)) (hε : 0 < ε) (hεz : ε ≤ z₀)
    {y₀ : Space n} (hy₀ : y₀ ∈ ball (0 : Space n) (R : ℝ)) :
    F (point n (z₀, y₀)) =
      F (backwardCharacteristicCurve hb (m : ℝ) (L : ℝ) z₀ y₀ ε) := by
  let ξ := backwardCharacteristicCurve hb (m : ℝ) (L : ℝ) z₀ y₀
  have hmaps : MapsTo ξ (Icc ε z₀)
      (Cylinder.domain (L : ℝ) (ball (0 : Space n) (R : ℝ))) :=
    backwardCharacteristicCurve_maps_domain hR hm hb hrad hz₀ hε hεz hy₀
  have hder : ∀ t ∈ Icc ε z₀,
      HasDerivWithinAt ξ (characteristicField n (m : ℝ) b (ξ t)) (Icc ε z₀) t := by
    intro t ht
    exact backwardCharacteristicCurve_hasDerivWithinAt hR hm hb hrad
      (Ioo_subset_Icc_self hz₀) hε.le (ball_subset_closedBall hy₀) ht
  have hcont : ContinuousOn ξ (Icc ε z₀) := HasDerivWithinAt.continuousOn hder
  have heq := constant_on_integral_curve
    (O := Cylinder.domain (L : ℝ) (ball (0 : Space n) (R : ℝ)))
    (a := characteristicField n (m : ℝ) b) (F := F)
    (Cylinder.domain_open Metric.isOpen_ball)
    (characteristicField_lipschitzOn hm hb)
    (hF.mono domain_subset_closedBallCylinder) htransport hεz hcont hder hmaps
  simpa only [ξ, backwardCharacteristicCurve_terminal] using heq

theorem characteristic_formula_interior {n : ℕ} {R L m K LF : ℝ≥0}
    {b : Space n → Space n} {q : Space n → ℝ} {F : Space (n + 1) → ℝ}
    (hR : 0 < (R : ℝ)) (hm : 0 < (m : ℝ))
    (hb : LipschitzOnWith K b (closedBall 0 (R : ℝ)))
    (hrad : ∀ x ∈ closedBall (0 : Space n) (R : ℝ), 0 ≤ inner ℝ x (b x))
    (hF : LipschitzOnWith LF F (closedBallCylinder n (L : ℝ) (R : ℝ)))
    (hentrance : ∀ y ∈ closedBall (0 : Space n) (R : ℝ), F (point n (0, y)) = q y)
    (htransport : ∀ᵐ x ∂volume.restrict (Cylinder.domain (L : ℝ) (ball 0 (R : ℝ))),
      inner ℝ (characteristicField n (m : ℝ) b x) (gradient F x) = 0)
    {z₀ : ℝ} (hz₀ : z₀ ∈ Ioo 0 (L : ℝ))
    {y₀ : Space n} (hy₀ : y₀ ∈ ball (0 : Space n) (R : ℝ)) :
    F (point n (z₀, y₀)) =
      q ((characteristicFlow hb (m : ℝ) (L : ℝ)).toFun
        (characteristicTime (m : ℝ) z₀) y₀) := by
  let G := characteristicFlow hb (m : ℝ) (L : ℝ)
  let ε : ℕ → ℝ := fun i => z₀ * (1 / ((i : ℝ) + 1))
  have hεpos (i : ℕ) : 0 < ε i := by
    dsimp only [ε]
    exact mul_pos hz₀.1 (one_div_pos.mpr (by positivity))
  have hεle (i : ℕ) : ε i ≤ z₀ := by
    have hi0 : 0 ≤ (i : ℝ) := Nat.cast_nonneg i
    have hi : (1 : ℝ) ≤ (i : ℝ) + 1 := by linarith
    have hone : 1 / ((i : ℝ) + 1) ≤ 1 := (div_le_one (by positivity)).2 hi
    dsimp only [ε]
    nlinarith [mul_le_mul_of_nonneg_left hone hz₀.1.le]
  have hεlim : Tendsto ε atTop (𝓝 0) := by
    simpa only [ε, mul_zero] using
      (tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ)).const_mul z₀
  let s : ℕ → ℝ := fun i => characteristicTime (m : ℝ) z₀ -
    characteristicTime (m : ℝ) (ε i)
  have htεlim : Tendsto (fun i => characteristicTime (m : ℝ) (ε i)) atTop (𝓝 0) := by
    unfold characteristicTime
    have h := (hεlim.pow 2).div_const (2 * (m : ℝ) ^ 2)
    simpa using h
  have hslim : Tendsto s atTop (𝓝 (characteristicTime (m : ℝ) z₀)) := by
    simpa only [s, sub_zero] using tendsto_const_nhds.sub htεlim
  have hsMem (i : ℕ) : s i ∈ Icc 0 (characteristicTime (m : ℝ) (L : ℝ)) := by
    exact backwardCharacteristicCurve_time_mem hm (Ioo_subset_Icc_self hz₀)
      (hεpos i).le ⟨le_rfl, hεle i⟩
  have hs0Mem : characteristicTime (m : ℝ) z₀ ∈
      Icc 0 (characteristicTime (m : ℝ) (L : ℝ)) :=
    ⟨characteristicTime_nonneg _ _, characteristicTime_le (Ioo_subset_Icc_self hz₀)⟩
  have hGcont : ContinuousOn (fun t => G.toFun t y₀)
      (Icc 0 (characteristicTime (m : ℝ) (L : ℝ))) :=
    HasDerivWithinAt.continuousOn (G.hasDeriv y₀)
  have hsWithin : Tendsto s atTop
      (𝓝[ Icc 0 (characteristicTime (m : ℝ) (L : ℝ))]
        characteristicTime (m : ℝ) z₀) :=
    tendsto_nhdsWithin_iff.mpr ⟨hslim, Eventually.of_forall hsMem⟩
  have hGlim : Tendsto (fun i => G.toFun (s i) y₀) atTop
      (𝓝 (G.toFun (characteristicTime (m : ℝ) z₀) y₀)) :=
    Filter.Tendsto.comp (hGcont (characteristicTime (m : ℝ) z₀) hs0Mem) hsWithin
  have hcurveLim : Tendsto
      (fun i => backwardCharacteristicCurve hb (m : ℝ) (L : ℝ) z₀ y₀ (ε i))
      atTop (𝓝 (point n (0, G.toFun (characteristicTime (m : ℝ) z₀) y₀))) := by
    have hp := hεlim.prodMk_nhds hGlim
    exact Filter.Tendsto.comp (point n).continuous.continuousAt (by
      simpa only [backwardCharacteristicCurve, G, s] using hp)
  have htargetY : G.toFun (characteristicTime (m : ℝ) z₀) y₀ ∈
      closedBall (0 : Space n) (R : ℝ) :=
    ballBackwardFlow_maps_closedBall hR hb hrad (characteristicTime_nonneg _ _)
      hs0Mem (ball_subset_closedBall hy₀)
  have htarget : point n (0, G.toFun (characteristicTime (m : ℝ) z₀) y₀) ∈
      closedBallCylinder n (L : ℝ) (R : ℝ) := by
    exact ⟨⟨le_rfl, by exact L.coe_nonneg⟩, htargetY⟩
  have hcurveMem (i : ℕ) :
      backwardCharacteristicCurve hb (m : ℝ) (L : ℝ) z₀ y₀ (ε i) ∈
        closedBallCylinder n (L : ℝ) (R : ℝ) :=
    domain_subset_closedBallCylinder
      (backwardCharacteristicCurve_maps_domain hR hm hb hrad hz₀
        (hεpos i) (hεle i) hy₀ ⟨le_rfl, hεle i⟩)
  have hcurveWithin : Tendsto
      (fun i => backwardCharacteristicCurve hb (m : ℝ) (L : ℝ) z₀ y₀ (ε i))
      atTop (𝓝[closedBallCylinder n (L : ℝ) (R : ℝ)]
        (point n (0, G.toFun (characteristicTime (m : ℝ) z₀) y₀))) :=
    tendsto_nhdsWithin_iff.mpr ⟨hcurveLim, Eventually.of_forall hcurveMem⟩
  have hFlim : Tendsto
      (fun i => F (backwardCharacteristicCurve hb (m : ℝ) (L : ℝ) z₀ y₀ (ε i)))
      atTop (𝓝 (F (point n (0, G.toFun (characteristicTime (m : ℝ) z₀) y₀)))) :=
    Filter.Tendsto.comp (hF.continuousOn _ htarget) hcurveWithin
  have hconst : Tendsto
      (fun i => F (backwardCharacteristicCurve hb (m : ℝ) (L : ℝ) z₀ y₀ (ε i)))
      atTop (𝓝 (F (point n (z₀, y₀)))) := by
    apply tendsto_const_nhds.congr'
    exact Eventually.of_forall fun i =>
      (characteristic_value_eq_epsilon hR hm hb hrad hF htransport hz₀
        (hεpos i) (hεle i) hy₀)
  have heq := tendsto_nhds_unique hconst hFlim
  rw [heq, hentrance _ htargetY]

theorem characteristicProfile_formula {n : ℕ} {R K : ℝ≥0}
    {b : Space n → Space n} (hb : LipschitzOnWith K b (closedBall 0 (R : ℝ)))
    (m L : ℝ) (q : Space n → ℝ) (z : ℝ) (y : Space n) :
    characteristicProfile hb m L q (point n (z, y)) =
      q ((characteristicFlow hb m L).toFun (characteristicTime m z) y) := by
  change q ((characteristicFlow hb m L).toFun (characteristicTime m z)
    ((coordinate n (point n (z, y))).2)) = _
  rw [coordinate_point]

theorem characteristicProfile_entrance {n : ℕ} {R K : ℝ≥0}
    {b : Space n → Space n} (hb : LipschitzOnWith K b (closedBall 0 (R : ℝ)))
    (m L : ℝ) (q : Space n → ℝ) (y : Space n) :
    characteristicProfile hb m L q (point n (0, y)) = q y := by
  rw [characteristicProfile_formula]
  rw [show characteristicTime m 0 = 0 by simp [characteristicTime]]
  exact congrArg q ((characteristicFlow hb m L).initial y)

theorem characteristicProfile_backwardCurve_eq {n : ℕ} {R K m : ℝ≥0}
    {b : Space n → Space n} (hb : LipschitzOnWith K b (closedBall 0 (R : ℝ)))
    (hm : 0 < (m : ℝ)) {L z₀ t : ℝ} (hz₀ : z₀ ∈ Icc 0 L)
    (ht : t ∈ Icc 0 z₀) (q : Space n → ℝ) (y₀ : Space n) :
    characteristicProfile hb (m : ℝ) L q
        (backwardCharacteristicCurve hb (m : ℝ) L z₀ y₀ t) =
      characteristicProfile hb (m : ℝ) L q (point n (z₀, y₀)) := by
  let G := characteristicFlow hb (m : ℝ) L
  let s : ℝ := characteristicTime (m : ℝ) z₀ - characteristicTime (m : ℝ) t
  have hsMem : s ∈ Icc 0 (characteristicTime (m : ℝ) L) :=
    backwardCharacteristicCurve_time_mem hm hz₀ le_rfl ht
  have htt : characteristicTime (m : ℝ) t ∈ Icc 0 (characteristicTime (m : ℝ) L) :=
    ⟨characteristicTime_nonneg _ _, characteristicTime_le ⟨ht.1, ht.2.trans hz₀.2⟩⟩
  have hsum : s + characteristicTime (m : ℝ) t ≤ characteristicTime (m : ℝ) L := by
    dsimp only [s]
    have hzL := characteristicTime_le (m := (m : ℝ)) hz₀
    linarith
  have hcomp := G.composition y₀ s (characteristicTime (m : ℝ) t)
    hsMem.1 htt.1 hsum
  change characteristicProfile hb (m : ℝ) L q
      (point n (t, G.toFun s y₀)) = _
  rw [characteristicProfile_formula, characteristicProfile_formula]
  rw [← hcomp]
  congr 2
  dsimp only [s]
  ring

theorem characteristicProfile_pde_at_differentiable {n : ℕ} {R L m K : ℝ≥0}
    {b : Space n → Space n} {q : Space n → ℝ}
    (hR : 0 < (R : ℝ)) (hm : 0 < (m : ℝ))
    (hb : LipschitzOnWith K b (closedBall 0 (R : ℝ)))
    (hrad : ∀ x ∈ closedBall (0 : Space n) (R : ℝ), 0 ≤ inner ℝ x (b x))
    {x : Space (n + 1)} (hx : x ∈ Cylinder.domain (L : ℝ) (ball 0 (R : ℝ)))
    (hdiff : DifferentiableAt ℝ (characteristicProfile hb (m : ℝ) (L : ℝ) q) x) :
    inner ℝ (characteristicField n (m : ℝ) b x)
      (gradient (characteristicProfile hb (m : ℝ) (L : ℝ) q) x) = 0 := by
  let z₀ : ℝ := axial n x
  let y₀ : Space n := transverse n x
  have hxpoint : point n (z₀, y₀) = x := point_coordinate n x
  have hz₀ : z₀ ∈ Ioo 0 (L : ℝ) := hx.1
  have hy₀ : y₀ ∈ ball (0 : Space n) (R : ℝ) := hx.2
  let ε : ℝ := z₀ / 2
  have hε : 0 < ε := by dsimp only [ε]; linarith [hz₀.1]
  have hεz : ε < z₀ := by dsimp only [ε]; linarith [hz₀.1]
  let ξ := backwardCharacteristicCurve hb (m : ℝ) (L : ℝ) z₀ y₀
  have hξder : ∀ t ∈ Icc ε z₀,
      HasDerivWithinAt ξ (characteristicField n (m : ℝ) b (ξ t)) (Icc ε z₀) t := by
    intro t ht
    exact backwardCharacteristicCurve_hasDerivWithinAt hR hm hb hrad
      (Ioo_subset_Icc_self hz₀) hε.le (ball_subset_closedBall hy₀) ht
  have hcurveEnd := hξder z₀ (right_mem_Icc.mpr hεz.le)
  have hξend : ξ z₀ = x := by
    simpa only [ξ, backwardCharacteristicCurve_terminal] using hxpoint
  have hdiff' : DifferentiableAt ℝ (characteristicProfile hb (m : ℝ) (L : ℝ) q) (ξ z₀) := by
    rw [hξend]
    exact hdiff
  have hcomp := hdiff'.hasFDerivAt.comp_hasDerivWithinAt z₀ hcurveEnd
  rw [hξend] at hcomp
  have heqOn : EqOn
      (fun t => characteristicProfile hb (m : ℝ) (L : ℝ) q (ξ t))
      (fun _ => characteristicProfile hb (m : ℝ) (L : ℝ) q x) (Icc ε z₀) := by
    intro t ht
    rw [← hxpoint]
    exact characteristicProfile_backwardCurve_eq hb hm (Ioo_subset_Icc_self hz₀)
      ⟨hε.le.trans ht.1, ht.2⟩ q y₀
  have hzero : HasDerivWithinAt
      (fun t => characteristicProfile hb (m : ℝ) (L : ℝ) q (ξ t)) 0 (Icc ε z₀) z₀ := by
    apply (hasDerivWithinAt_const z₀ (Icc ε z₀)
      (characteristicProfile hb (m : ℝ) (L : ℝ) q x)).congr_of_eventuallyEq
        (heqOn.eventuallyEq_of_mem self_mem_nhdsWithin)
    exact heqOn (right_mem_Icc.mpr hεz.le)
  have hud : UniqueDiffWithinAt ℝ (Icc ε z₀) z₀ :=
    (uniqueDiffOn_Icc hεz).uniqueDiffWithinAt (right_mem_Icc.mpr hεz.le)
  have hderivZero :
      (fderiv ℝ (characteristicProfile hb (m : ℝ) (L : ℝ) q) x)
        (characteristicField n (m : ℝ) b x) = 0 :=
    (hcomp.derivWithin hud).symm.trans (hzero.derivWithin hud)
  rw [real_inner_comm, inner_gradient_left]
  exact hderivZero

theorem characteristicProfile_lipschitzOn {n : ℕ} {R L m K Q : ℝ≥0}
    {b : Space n → Space n} {q : Space n → ℝ}
    (hR : 0 < (R : ℝ)) (hm : 0 < (m : ℝ))
    (hb : LipschitzOnWith K b (closedBall 0 (R : ℝ)))
    (hrad : ∀ x ∈ closedBall (0 : Space n) (R : ℝ), 0 ≤ inner ℝ x (b x))
    (hq : LipschitzOnWith Q q (closedBall 0 (R : ℝ))) :
    ∃ C : ℝ≥0, LipschitzOnWith C (characteristicProfile hb (m : ℝ) (L : ℝ) q)
      (closedBallCylinder n (L : ℝ) (R : ℝ)) := by
  let T : ℝ := characteristicTime (m : ℝ) (L : ℝ)
  let M : ℝ := (ballFieldBound R K b : ℝ)
  let A : ℝ := M * ((L : ℝ) / (m : ℝ) ^ 2) + Real.exp ((K : ℝ) * T)
  have hA : 0 ≤ A := by
    dsimp only [A, M]
    positivity
  let C : ℝ≥0 := ⟨(Q : ℝ) * A, mul_nonneg Q.coe_nonneg hA⟩
  refine ⟨C, LipschitzOnWith.of_dist_le_mul ?_⟩
  intro x hx y hy
  let G := characteristicFlow hb (m : ℝ) (L : ℝ)
  have htx : characteristicTime (m : ℝ) (axial n x) ∈ Icc 0 T := by
    exact ⟨characteristicTime_nonneg _ _, characteristicTime_le hx.1⟩
  have hty : characteristicTime (m : ℝ) (axial n y) ∈ Icc 0 T := by
    exact ⟨characteristicTime_nonneg _ _, characteristicTime_le hy.1⟩
  have hxc := hx.2
  have hyc := hy.2
  have hGx : G.toFun (characteristicTime (m : ℝ) (axial n x)) (transverse n x) ∈
      closedBall (0 : Space n) (R : ℝ) := by
    exact ballBackwardFlow_maps_closedBall hR hb hrad (characteristicTime_nonneg _ _)
      htx hxc
  have hGy : G.toFun (characteristicTime (m : ℝ) (axial n y)) (transverse n y) ∈
      closedBall (0 : Space n) (R : ℝ) := by
    exact ballBackwardFlow_maps_closedBall hR hb hrad (characteristicTime_nonneg _ _)
      hty hyc
  have hzdist : |axial n x - axial n y| ≤ dist x y := by
    have h := axial_norm_le n (x - y)
    rw [map_sub, Real.norm_eq_abs] at h
    simpa only [dist_eq_norm] using h
  have hydist : dist (transverse n x) (transverse n y) ≤ dist x y := by
    have h := transverse_norm_le n (x - y)
    rw [map_sub] at h
    simpa only [dist_eq_norm] using h
  have htdist :
      |characteristicTime (m : ℝ) (axial n x) -
        characteristicTime (m : ℝ) (axial n y)| ≤
        ((L : ℝ) / (m : ℝ) ^ 2) * dist x y :=
    (characteristicTime_dist_le hm hx.1 hy.1).trans
      (mul_le_mul_of_nonneg_left hzdist (by positivity))
  have hflow := G.joint_dist (transverse n x) (transverse n y)
    (characteristicTime (m : ℝ) (axial n y))
    (characteristicTime (m : ℝ) (axial n x)) hty htx
  have hflow' :
      dist (G.toFun (characteristicTime (m : ℝ) (axial n x)) (transverse n x))
        (G.toFun (characteristicTime (m : ℝ) (axial n y)) (transverse n y)) ≤
        A * dist x y := by
    calc
      _ ≤ M * |characteristicTime (m : ℝ) (axial n x) -
            characteristicTime (m : ℝ) (axial n y)| +
          Real.exp ((K : ℝ) * T) * dist (transverse n x) (transverse n y) := hflow
      _ ≤ M * (((L : ℝ) / (m : ℝ) ^ 2) * dist x y) +
          Real.exp ((K : ℝ) * T) * dist x y := by gcongr
      _ = A * dist x y := by simp only [A]; ring
  calc
    dist (characteristicProfile hb (m : ℝ) (L : ℝ) q x)
        (characteristicProfile hb (m : ℝ) (L : ℝ) q y) ≤
        (Q : ℝ) * dist
          (G.toFun (characteristicTime (m : ℝ) (axial n x)) (transverse n x))
          (G.toFun (characteristicTime (m : ℝ) (axial n y)) (transverse n y)) := by
      simpa only [dist_eq_norm, characteristicProfile, G] using hq.norm_sub_le hGx hGy
    _ ≤ (Q : ℝ) * (A * dist x y) := mul_le_mul_of_nonneg_left hflow' Q.coe_nonneg
    _ = (C : ℝ) * dist x y := by
      change (Q : ℝ) * (A * dist x y) = ((Q : ℝ) * A) * dist x y
      ring

theorem characteristic_formula_closed {n : ℕ} {R L m K LF Q : ℝ≥0}
    {b : Space n → Space n} {q : Space n → ℝ} {F : Space (n + 1) → ℝ}
    (hR : 0 < (R : ℝ)) (hL : 0 < (L : ℝ)) (hm : 0 < (m : ℝ))
    (hb : LipschitzOnWith K b (closedBall 0 (R : ℝ)))
    (hrad : ∀ x ∈ closedBall (0 : Space n) (R : ℝ), 0 ≤ inner ℝ x (b x))
    (hq : LipschitzOnWith Q q (closedBall 0 (R : ℝ)))
    (hF : LipschitzOnWith LF F (closedBallCylinder n (L : ℝ) (R : ℝ)))
    (hentrance : ∀ y ∈ closedBall (0 : Space n) (R : ℝ), F (point n (0, y)) = q y)
    (htransport : ∀ᵐ x ∂volume.restrict (Cylinder.domain (L : ℝ) (ball 0 (R : ℝ))),
      inner ℝ (characteristicField n (m : ℝ) b x) (gradient F x) = 0) :
    EqOn F (characteristicProfile hb (m : ℝ) (L : ℝ) q)
      (closedBallCylinder n (L : ℝ) (R : ℝ)) := by
  obtain ⟨C, hprofile⟩ := characteristicProfile_lipschitzOn hR hm hb hrad hq
  have hopen : EqOn F (characteristicProfile hb (m : ℝ) (L : ℝ) q)
      (Cylinder.domain (L : ℝ) (ball (0 : Space n) (R : ℝ))) := by
    intro x hx
    rw [← point_coordinate n x]
    exact characteristic_formula_interior hR hm hb hrad hF hentrance htransport hx.1 hx.2
  apply hopen.of_subset_closure hF.continuousOn hprofile.continuousOn
    domain_subset_closedBallCylinder
  rw [← closure_domain_ball hL hR]

theorem characteristic_formula_everywhere {n : ℕ} {R L m K LF Q : ℝ≥0}
    {b : Space n → Space n} {q : Space n → ℝ} {F : Space (n + 1) → ℝ}
    (hR : 0 < (R : ℝ)) (hL : 0 < (L : ℝ)) (hm : 0 < (m : ℝ))
    (hb : LipschitzOnWith K b (closedBall 0 (R : ℝ)))
    (hrad : ∀ x ∈ closedBall (0 : Space n) (R : ℝ), 0 ≤ inner ℝ x (b x))
    (hq : LipschitzOnWith Q q (closedBall 0 (R : ℝ)))
    (hF : LipschitzOnWith LF F (closedBallCylinder n (L : ℝ) (R : ℝ)))
    (hentrance : ∀ y ∈ closedBall (0 : Space n) (R : ℝ), F (point n (0, y)) = q y)
    (htransport : ∀ᵐ x ∂volume.restrict (Cylinder.domain (L : ℝ) (ball 0 (R : ℝ))),
      inner ℝ (characteristicField n (m : ℝ) b x) (gradient F x) = 0)
    {z : ℝ} (hz : z ∈ Icc 0 (L : ℝ)) {y : Space n}
    (hy : y ∈ closedBall (0 : Space n) (R : ℝ)) :
    F (point n (z, y)) =
      q ((characteristicFlow hb (m : ℝ) (L : ℝ)).toFun
        (characteristicTime (m : ℝ) z) y) := by
  have heq := characteristic_formula_closed hR hL hm hb hrad hq hF hentrance htransport
    (show point n (z, y) ∈ closedBallCylinder n (L : ℝ) (R : ℝ) from ⟨hz, hy⟩)
  rw [heq, characteristicProfile_formula]

theorem characteristicProfile_pde_ae {n : ℕ} {R L m K Q : ℝ≥0}
    {b : Space n → Space n} {q : Space n → ℝ}
    (hR : 0 < (R : ℝ)) (hm : 0 < (m : ℝ))
    (hb : LipschitzOnWith K b (closedBall 0 (R : ℝ)))
    (hrad : ∀ x ∈ closedBall (0 : Space n) (R : ℝ), 0 ≤ inner ℝ x (b x))
    (hq : LipschitzOnWith Q q (closedBall 0 (R : ℝ))) :
    ∀ᵐ x ∂volume.restrict (Cylinder.domain (L : ℝ) (ball 0 (R : ℝ))),
      inner ℝ (characteristicField n (m : ℝ) b x)
        (gradient (characteristicProfile hb (m : ℝ) (L : ℝ) q) x) = 0 := by
  obtain ⟨C, hprofile⟩ := characteristicProfile_lipschitzOn hR hm hb hrad hq
  let O := Cylinder.domain (L : ℝ) (ball (0 : Space n) (R : ℝ))
  have hopen : IsOpen O := Cylinder.domain_open Metric.isOpen_ball
  have hLipO : LipschitzOnWith C (characteristicProfile hb (m : ℝ) (L : ℝ) q) O :=
    hprofile.mono domain_subset_closedBallCylinder
  filter_upwards [LipschitzAnalysis.ae_differentiableAt_on hopen hLipO,
    ae_restrict_mem hopen.measurableSet] with x hdiff hx
  exact characteristicProfile_pde_at_differentiable hR hm hb hrad hx hdiff

theorem characteristicProfile_hasH1Gradient {n : ℕ} {R L m K Q : ℝ≥0}
    {b : Space n → Space n} {q : Space n → ℝ}
    (hR : 0 < (R : ℝ)) (hm : 0 < (m : ℝ))
    (hb : LipschitzOnWith K b (closedBall 0 (R : ℝ)))
    (hrad : ∀ x ∈ closedBall (0 : Space n) (R : ℝ), 0 ≤ inner ℝ x (b x))
    (hq : LipschitzOnWith Q q (closedBall 0 (R : ℝ))) :
    HasH1Gradient (Cylinder.domain (L : ℝ) (ball 0 (R : ℝ)))
      (characteristicProfile hb (m : ℝ) (L : ℝ) q)
      (gradient (characteristicProfile hb (m : ℝ) (L : ℝ) q)) := by
  obtain ⟨C, hprofile⟩ := characteristicProfile_lipschitzOn hR hm hb hrad hq
  exact LipschitzAnalysis.hasH1Gradient_of_lipschitzOn_bounded
    (Cylinder.domain_open Metric.isOpen_ball)
    (Cylinder.domain_bounded Metric.isBounded_ball)
    (hprofile.mono domain_subset_closedBallCylinder)

theorem characteristic_formula_of_weak_gradient {n : ℕ} {R L m K LF Q : ℝ≥0}
    {b : Space n → Space n} {q : Space n → ℝ} {F : Space (n + 1) → ℝ}
    {DF : Space (n + 1) → Space (n + 1)}
    (hR : 0 < (R : ℝ)) (hL : 0 < (L : ℝ)) (hm : 0 < (m : ℝ))
    (hb : LipschitzOnWith K b (closedBall 0 (R : ℝ)))
    (hrad : ∀ x ∈ closedBall (0 : Space n) (R : ℝ), 0 ≤ inner ℝ x (b x))
    (hq : LipschitzOnWith Q q (closedBall 0 (R : ℝ)))
    (hF : LipschitzOnWith LF F (closedBallCylinder n (L : ℝ) (R : ℝ)))
    (hentrance : ∀ y ∈ closedBall (0 : Space n) (R : ℝ), F (point n (0, y)) = q y)
    (hweak : HasH1Gradient (Cylinder.domain (L : ℝ) (ball 0 (R : ℝ))) F DF)
    (htransport : ∀ᵐ x ∂volume.restrict (Cylinder.domain (L : ℝ) (ball 0 (R : ℝ))),
      inner ℝ (characteristicField n (m : ℝ) b x) (DF x) = 0) :
    EqOn F (characteristicProfile hb (m : ℝ) (L : ℝ) q)
      (closedBallCylinder n (L : ℝ) (R : ℝ)) := by
  let O := Cylinder.domain (L : ℝ) (ball (0 : Space n) (R : ℝ))
  have hopen : IsOpen O := Cylinder.domain_open Metric.isOpen_ball
  have hbounded : Bornology.IsBounded O := Cylinder.domain_bounded Metric.isBounded_ball
  have hcanonical : HasH1Gradient O F (gradient F) :=
    LipschitzAnalysis.hasH1Gradient_of_lipschitzOn_bounded hopen hbounded
      (hF.mono domain_subset_closedBallCylinder)
  have hgrad : DF =ᵐ[volume.restrict O] gradient F := hweak.unique hcanonical hopen
  have htransport' : ∀ᵐ x ∂volume.restrict O,
      inner ℝ (characteristicField n (m : ℝ) b x) (gradient F x) = 0 := by
    filter_upwards [htransport, hgrad] with x ht hg
    rwa [← hg]
  exact characteristic_formula_closed hR hL hm hb hrad hq hF hentrance htransport'

/-- Existence, pointwise formula, classical-a.e. uniqueness and distributional
uniqueness for the radial-sign transport problem on a closed ball cylinder. -/
theorem ball_characteristics_explicit {n : ℕ} {R L m K Q : ℝ≥0}
    {b : Space n → Space n} {q : Space n → ℝ}
    (hR : 0 < (R : ℝ)) (hL : 0 < (L : ℝ)) (hm : 0 < (m : ℝ))
    (hb : LipschitzOnWith K b (closedBall 0 (R : ℝ)))
    (hrad : ∀ x ∈ closedBall (0 : Space n) (R : ℝ), 0 ≤ inner ℝ x (b x))
    (hq : LipschitzOnWith Q q (closedBall 0 (R : ℝ))) :
    ∃ (F : Space (n + 1) → ℝ) (C : ℝ≥0),
      LipschitzOnWith C F (closedBallCylinder n (L : ℝ) (R : ℝ)) ∧
      (∀ y ∈ closedBall (0 : Space n) (R : ℝ), F (point n (0, y)) = q y) ∧
      HasH1Gradient (Cylinder.domain (L : ℝ) (ball 0 (R : ℝ))) F (gradient F) ∧
      (∀ᵐ x ∂volume.restrict (Cylinder.domain (L : ℝ) (ball 0 (R : ℝ))),
        inner ℝ (characteristicField n (m : ℝ) b x) (gradient F x) = 0) ∧
      (∀ z ∈ Icc 0 (L : ℝ), ∀ y ∈ closedBall (0 : Space n) (R : ℝ),
        F (point n (z, y)) =
          q ((characteristicFlow hb (m : ℝ) (L : ℝ)).toFun
            (characteristicTime (m : ℝ) z) y)) ∧
      (∀ (F' : Space (n + 1) → ℝ) (C' : ℝ≥0),
        LipschitzOnWith C' F' (closedBallCylinder n (L : ℝ) (R : ℝ)) →
        (∀ y ∈ closedBall (0 : Space n) (R : ℝ), F' (point n (0, y)) = q y) →
        (∀ᵐ x ∂volume.restrict (Cylinder.domain (L : ℝ) (ball 0 (R : ℝ))),
          inner ℝ (characteristicField n (m : ℝ) b x) (gradient F' x) = 0) →
        EqOn F' F (closedBallCylinder n (L : ℝ) (R : ℝ))) ∧
      (∀ (F' : Space (n + 1) → ℝ) (DF' : Space (n + 1) → Space (n + 1))
          (C' : ℝ≥0),
        LipschitzOnWith C' F' (closedBallCylinder n (L : ℝ) (R : ℝ)) →
        (∀ y ∈ closedBall (0 : Space n) (R : ℝ), F' (point n (0, y)) = q y) →
        HasH1Gradient (Cylinder.domain (L : ℝ) (ball 0 (R : ℝ))) F' DF' →
        (∀ᵐ x ∂volume.restrict (Cylinder.domain (L : ℝ) (ball 0 (R : ℝ))),
          inner ℝ (characteristicField n (m : ℝ) b x) (DF' x) = 0) →
        EqOn F' F (closedBallCylinder n (L : ℝ) (R : ℝ))) := by
  let F := characteristicProfile hb (m : ℝ) (L : ℝ) q
  obtain ⟨C, hF⟩ := characteristicProfile_lipschitzOn hR hm hb hrad hq
  have hentrance : ∀ y ∈ closedBall (0 : Space n) (R : ℝ), F (point n (0, y)) = q y := by
    intro y _
    exact characteristicProfile_entrance hb (m : ℝ) (L : ℝ) q y
  have hweak : HasH1Gradient (Cylinder.domain (L : ℝ) (ball 0 (R : ℝ))) F (gradient F) :=
    characteristicProfile_hasH1Gradient hR hm hb hrad hq
  have hpde : ∀ᵐ x ∂volume.restrict (Cylinder.domain (L : ℝ) (ball 0 (R : ℝ))),
      inner ℝ (characteristicField n (m : ℝ) b x) (gradient F x) = 0 :=
    characteristicProfile_pde_ae hR hm hb hrad hq
  refine ⟨F, C, hF, hentrance, hweak, hpde, ?_, ?_, ?_⟩
  · intro z _ y _
    exact characteristicProfile_formula hb (m : ℝ) (L : ℝ) q z y
  · intro F' C' hF' hentrance' hpde'
    simpa only [F] using
      characteristic_formula_closed hR hL hm hb hrad hq hF' hentrance' hpde'
  · intro F' DF' C' hF' hentrance' hweak' hpde'
    simpa only [F] using
      characteristic_formula_of_weak_gradient hR hL hm hb hrad hq hF'
        hentrance' hweak' hpde'

end Characteristics

end HotSpots.WeakTransport
