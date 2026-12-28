import HotSpots.Wings.Confinement.WingActualBarrier
import HotSpots.Wings.Confinement.SlabTraceEstimates

noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 800000
open MeasureTheory Set Filter Metric
open scoped NNReal Topology

namespace HotSpots.Wing
open Cylinder WeightedSobolev

theorem point_same_transverse_dist {n : ℕ} (s t : ℝ) (y : Space n) :
    dist (point n (s, y)) (point n (t, y)) = dist s t := by
  rw [dist_eq_norm, dist_eq_norm]
  have h := norm_sq_split n (point n (s, y) - point n (t, y))
  simp only [map_sub, coordinate_point, Prod.fst_sub, Prod.snd_sub, sub_self,
    norm_zero, zero_pow (by norm_num : (2 : ℕ) ≠ 0), add_zero] at h
  rw [Real.norm_eq_abs] at h
  rw [Real.norm_eq_abs]
  nlinarith [norm_nonneg (point n (s, y) - point n (t, y)), abs_nonneg (s - t)]

theorem transition_abs_le {n : ℕ} (hn : 0 < n) {m a CL : ℝ} (hm : 0 < m)
    (ha : 0 ≤ a) (hCL : 0 ≤ CL) (f : Space (n + 1) → ℝ)
    (hf : ContinuousOn f (closure (Wing.domain n m)))
    (hLip : LipschitzOnWith
      ((CL * maxOn (closure (Wing.domain n m)) (fun z => |f z|)).toNNReal) f
      (closure (Wing.domain n m)))
    {z : Space (n + 1)} (hz : z ∈ closure (Wing.domain n m))
    (hs : (coordinate n z).1 ∈ Icc (-4 - a) (4 + a)) :
    |f z| ≤ maxOn (closure (CorePotential.core n)) (fun q => |f q|) +
      CL * a * maxOn (closure (Wing.domain n m)) (fun q => |f q|) := by
  let M := maxOn (closure (Wing.domain n m)) (fun q => |f q|)
  let Mc := maxOn (closure (CorePotential.core n)) (fun q => |f q|)
  have hDn : (closure (Wing.domain n m)).Nonempty :=
    (Wing.domain_nonempty hn hm).mono subset_closure
  obtain ⟨zM, hzM, hzMeq⟩ := DomainBasics.maxOn_attained
    (Wing.domain_bounded n m).isCompact_closure hDn hf.abs
  have hM0 : 0 ≤ M := by
    dsimp only [M]
    rw [← hzMeq]
    exact abs_nonneg _
  have hCn : (closure (CorePotential.core n)).Nonempty :=
    (slab_nonempty (by norm_num : (-4 : ℝ) < 4)
      (nonempty_ball.mpr (CoreMarginal.radius_pos hn))).mono subset_closure
  have hfC : ContinuousOn f (closure (CorePotential.core n)) :=
    hf.mono (closure_mono (Wing.core_subset_domain hm))
  have hcoord := Wing.closure_slab_coordinates n (-4 - length m) (4 + length m)
    (2 * Real.sqrt n) hz
  let s := (coordinate n z).1
  let y := (coordinate n z).2
  have hzpoint : point n (s, y) = z := point_coordinate n z
  have hy : y ∈ closure (ball (0 : Space n) (2 * Real.sqrt n)) := by
    rw [closure_ball _ (CoreMarginal.radius_pos hn).ne']
    exact hcoord.2
  obtain ⟨q, hqC, hdq⟩ : ∃ q ∈ closure (CorePotential.core n), dist z q ≤ a := by
    by_cases hl : s < -4
    · refine ⟨point n (-4, y), slab_point_mem_closure
        (by norm_num : (-4 : ℝ) < 4) ⟨le_rfl, by norm_num⟩ hy, ?_⟩
      rw [← hzpoint, point_same_transverse_dist, Real.dist_eq,
        abs_of_nonpos (by linarith)]
      have hslow : -4 - a ≤ s := hs.1
      dsimp only [s] at hslow ⊢
      linarith
    · by_cases hr : 4 < s
      · refine ⟨point n (4, y), slab_point_mem_closure
          (by norm_num : (-4 : ℝ) < 4) ⟨by norm_num, le_rfl⟩ hy, ?_⟩
        rw [← hzpoint, point_same_transverse_dist, Real.dist_eq,
          abs_of_nonneg (by linarith)]
        have hsup : s ≤ 4 + a := hs.2
        dsimp only [s] at hsup ⊢
        linarith
      · refine ⟨point n (s, y), slab_point_mem_closure
          (by norm_num : (-4 : ℝ) < 4) ⟨by linarith, by linarith⟩ hy, ?_⟩
        rw [hzpoint, dist_self]
        exact ha
  have hqD : q ∈ closure (Wing.domain n m) := closure_mono (Wing.core_subset_domain hm) hqC
  have hqMc : |f q| ≤ Mc :=
    (DomainBasics.maxOn_isLUB
      (Cylinder.slab_bounded isBounded_ball).isCompact_closure hCn hfC.abs).1 ⟨q, hqC, rfl⟩
  have hcoef : (↑((CL * M).toNNReal) : ℝ) = CL * M :=
    Real.coe_toNNReal _ (mul_nonneg hCL hM0)
  have hdiff := hLip.dist_le_mul z hz q hqD
  change dist (f z) (f q) ≤ (↑((CL * M).toNNReal) : ℝ) * dist z q at hdiff
  rw [hcoef, Real.dist_eq] at hdiff
  calc
    |f z| = |(f z - f q) + f q| := by ring_nf
    _ ≤ |f z - f q| + |f q| := abs_add_le _ _
    _ ≤ CL * M * dist z q + Mc := add_le_add hdiff hqMc
    _ ≤ CL * M * a + Mc := by
      simpa only [add_comm] using
        (add_le_add_right (mul_le_mul_of_nonneg_left hdq (mul_nonneg hCL hM0)) Mc)
    _ = Mc + CL * a * M := by ring

theorem wing_max_absorption_inequality {n : ℕ} (hn : 0 < n) {m a beta ell CL : ℝ}
    (hm : 0 < m) (hell : 0 < ell) (ha : 0 ≤ a) (haL : a < length m)
    (hbeta : 0 ≤ beta) (hCL : 0 ≤ CL) (f : Space (n + 1) → ℝ)
    (hf : ContinuousOn f (closure (Wing.domain n m)))
    (hLip : LipschitzOnWith
      ((CL * maxOn (closure (Wing.domain n m)) (fun z => |f z|)).toNNReal) f
      (closure (Wing.domain n m)))
    (hright : ∀ z ∈ closure (pureRightDomain n m a),
      |f z| ≤
        (maxOn (closure (CorePotential.core n)) (fun q => |f q|) +
          CL * a * maxOn (closure (Wing.domain n m)) (fun q => |f q|)) *
        affineAxial n 4 (beta / Real.sqrt ell) z)
    (hleft : ∀ z ∈ closure (pureLeftDomain n m a),
      |f z| ≤
        (maxOn (closure (CorePotential.core n)) (fun q => |f q|) +
          CL * a * maxOn (closure (Wing.domain n m)) (fun q => |f q|)) *
        affineAxial n 4 (beta / Real.sqrt ell) (reflection n z)) :
    maxOn (closure (Wing.domain n m)) (fun z => |f z|) ≤
      (1 + beta * length m / Real.sqrt ell) *
        (maxOn (closure (CorePotential.core n)) (fun q => |f q|) +
          CL * a * maxOn (closure (Wing.domain n m)) (fun q => |f q|)) := by
  let M := maxOn (closure (Wing.domain n m)) (fun q => |f q|)
  let Mc := maxOn (closure (CorePotential.core n)) (fun q => |f q|)
  let B := 1 + beta * length m / Real.sqrt ell
  let H := Mc + CL * a * M
  have hsqrt : 0 < Real.sqrt ell := Real.sqrt_pos.mpr hell
  have hk : 0 ≤ beta / Real.sqrt ell := div_nonneg hbeta hsqrt.le
  have hB : 1 ≤ B := by
    dsimp only [B]
    have ht : 0 ≤ beta * length m / Real.sqrt ell :=
      div_nonneg (mul_nonneg hbeta (length_pos hm).le) hsqrt.le
    linarith
  have hDn : (closure (Wing.domain n m)).Nonempty :=
    (Wing.domain_nonempty hn hm).mono subset_closure
  obtain ⟨zM, hzM, hzMeq⟩ := DomainBasics.maxOn_attained
    (Wing.domain_bounded n m).isCompact_closure hDn hf.abs
  have hM0 : 0 ≤ M := by
    dsimp only [M]
    rw [← hzMeq]
    exact abs_nonneg _
  have hCn : (closure (CorePotential.core n)).Nonempty :=
    (slab_nonempty (by norm_num : (-4 : ℝ) < 4)
      (nonempty_ball.mpr (CoreMarginal.radius_pos hn))).mono subset_closure
  have hfC : ContinuousOn f (closure (CorePotential.core n)) :=
    hf.mono (closure_mono (Wing.core_subset_domain hm))
  obtain ⟨zC, hzC, hzCeq⟩ := DomainBasics.maxOn_attained
    (Cylinder.slab_bounded isBounded_ball).isCompact_closure hCn hfC.abs
  have hMc0 : 0 ≤ Mc := by
    dsimp only [Mc]
    have heq : |f zC| = maxOn (closure (CorePotential.core n)) (fun q => |f q|) := by
      simpa only [CorePotential.core] using hzCeq
    rw [← heq]
    exact abs_nonneg _
  have hH : 0 ≤ H := by
    dsimp only [H]
    positivity
  have hcoord := Wing.closure_slab_coordinates n (-4 - length m) (4 + length m)
    (2 * Real.sqrt n) hzM
  let s := (coordinate n zM).1
  let y := (coordinate n zM).2
  have hzpoint : point n (s, y) = zM := point_coordinate n zM
  have hy : y ∈ closure (ball (0 : Space n) (2 * Real.sqrt n)) := by
    rw [closure_ball _ (CoreMarginal.radius_pos hn).ne']
    exact hcoord.2
  have hzbound : |f zM| ≤ B * H := by
    by_cases hr : 4 + a ≤ s
    · have hzR : zM ∈ closure (pureRightDomain n m a) := by
        rw [← hzpoint]
        exact slab_point_mem_closure (by linarith)
          ⟨hr, by exact hcoord.1.2⟩ hy
      have haff : affineAxial n 4 (beta / Real.sqrt ell) zM ≤ B := by
        change 1 + (beta / Real.sqrt ell) * ((coordinate n zM).1 - 4) ≤ B
        have hslen : (coordinate n zM).1 - 4 ≤ length m := by linarith [hcoord.1.2]
        calc
          _ ≤ 1 + (beta / Real.sqrt ell) * length m :=
            by simpa only [add_comm] using
              (add_le_add_left (mul_le_mul_of_nonneg_left hslen hk) 1)
          _ = B := by dsimp only [B]; ring
      calc
        |f zM| ≤ H * affineAxial n 4 (beta / Real.sqrt ell) zM := hright zM hzR
        _ ≤ H * B := mul_le_mul_of_nonneg_left haff hH
        _ = B * H := by ring
    · by_cases hl : s ≤ -4 - a
      · have hzL : zM ∈ closure (pureLeftDomain n m a) := by
          rw [← hzpoint]
          have hlo : -(4 + length m) ≤ s := by
            dsimp only [s]
            linarith [hcoord.1.1]
          have hhi : s ≤ -(4 + a) := by linarith
          exact slab_point_mem_closure (by linarith)
            ⟨hlo, hhi⟩ hy
        have haff : affineAxial n 4 (beta / Real.sqrt ell) (reflection n zM) ≤ B := by
          rw [affineAxial, axial_reflection]
          change 1 + (beta / Real.sqrt ell) * (-((coordinate n zM).1) - 4) ≤ B
          have hslen : -((coordinate n zM).1) - 4 ≤ length m := by
            linarith [hcoord.1.1]
          calc
            _ ≤ 1 + (beta / Real.sqrt ell) * length m :=
              by simpa only [add_comm] using
                (add_le_add_left (mul_le_mul_of_nonneg_left hslen hk) 1)
            _ = B := by dsimp only [B]; ring
        calc
          |f zM| ≤ H * affineAxial n 4 (beta / Real.sqrt ell) (reflection n zM) := hleft zM hzL
          _ ≤ H * B := mul_le_mul_of_nonneg_left haff hH
          _ = B * H := by ring
      · have htrans := transition_abs_le hn hm ha hCL f hf hLip hzM
          (show (coordinate n zM).1 ∈ Icc (-4 - a) (4 + a) by
            dsimp only [s] at hr hl
            exact ⟨le_of_not_ge hl, le_of_not_ge hr⟩)
        change |f zM| ≤ H at htrans
        exact htrans.trans (by
          have := mul_le_mul_of_nonneg_right hB hH
          simpa only [one_mul] using this)
  calc
    M = |f zM| := hzMeq.symm
    _ ≤ B * H := hzbound

theorem absorb_maximum {M Mc B t : ℝ} (_hM : 0 ≤ M) (_hB : 0 ≤ B) (_ht : 0 ≤ t)
    (hsmall : B * t < 1) (hineq : M ≤ B * (Mc + t * M)) :
    M ≤ B / (1 - B * t) * Mc := by
  rw [div_mul_eq_mul_div, le_div_iff₀ (sub_pos.mpr hsmall)]
  nlinarith [_hM, _hB, _ht, mul_nonneg _hB _ht]

def wingBarrierFactor (m beta ell : ℝ) : ℝ :=
  1 + beta * length m / Real.sqrt ell

def wingAbsorptionTheta (m beta CL C ell : ℝ) : ℝ :=
  wingBarrierFactor m beta ell * CL * C / Real.sqrt ell

def wingAbsorptionError (m beta CL C ell : ℝ) : ℝ :=
  wingBarrierFactor m beta ell / (1 - wingAbsorptionTheta m beta CL C ell) - 1

theorem wingBarrierFactor_tendsto (m beta : ℝ) :
    Tendsto (wingBarrierFactor m beta) atTop (𝓝 1) := by
  have hinv : Tendsto (fun ell : ℝ => (Real.sqrt ell)⁻¹) atTop (𝓝 0) :=
    tendsto_inv_atTop_zero.comp Real.tendsto_sqrt_atTop
  change Tendsto (fun ell : ℝ => 1 + beta * length m / Real.sqrt ell) atTop (𝓝 1)
  simpa only [div_eq_mul_inv, mul_zero, add_zero, zero_add, add_comm] using
    (hinv.const_mul (beta * length m)).const_add 1

theorem wingAbsorptionTheta_tendsto (m beta CL C : ℝ) :
    Tendsto (wingAbsorptionTheta m beta CL C) atTop (𝓝 0) := by
  have hinv : Tendsto (fun ell : ℝ => (Real.sqrt ell)⁻¹) atTop (𝓝 0) :=
    tendsto_inv_atTop_zero.comp Real.tendsto_sqrt_atTop
  have hsmall : Tendsto (fun ell : ℝ => CL * C * (Real.sqrt ell)⁻¹) atTop (𝓝 0) := by
    simpa only [mul_zero] using hinv.const_mul (CL * C)
  change Tendsto (fun ell : ℝ =>
    wingBarrierFactor m beta ell * CL * C / Real.sqrt ell) atTop (𝓝 0)
  simpa only [div_eq_mul_inv, mul_assoc, one_mul] using
    (wingBarrierFactor_tendsto m beta).mul hsmall

theorem wingAbsorptionError_tendsto (m beta CL C : ℝ) :
    Tendsto (wingAbsorptionError m beta CL C) atTop (𝓝 0) := by
  have hden : Tendsto (fun ell : ℝ => 1 - wingAbsorptionTheta m beta CL C ell)
      atTop (𝓝 1) := by
    simpa only [sub_zero] using
      tendsto_const_nhds.sub (wingAbsorptionTheta_tendsto m beta CL C)
  have hquot : Tendsto
      (fun ell : ℝ => wingBarrierFactor m beta ell /
        (1 - wingAbsorptionTheta m beta CL C ell)) atTop (𝓝 1) := by
    change Tendsto
      (wingBarrierFactor m beta / (fun ell : ℝ => 1 - wingAbsorptionTheta m beta CL C ell))
      atTop (𝓝 1)
    have h := (wingBarrierFactor_tendsto m beta).div hden (by norm_num : (1 : ℝ) ≠ 0)
    simpa only [one_div, inv_one] using h
  change Tendsto (fun ell : ℝ =>
    wingBarrierFactor m beta ell / (1 - wingAbsorptionTheta m beta CL C ell) - 1)
    atTop (𝓝 0)
  simpa only [sub_self] using hquot.sub_const 1

theorem reflection_maps_closure_domain {n : ℕ} (m : ℝ) :
    MapsTo (reflection n) (closure (Wing.domain n m)) (closure (Wing.domain n m)) := by
  intro z hz
  have hi : reflection n z ∈ closure (reflection n '' Wing.domain n m) :=
    image_closure_subset_closure_image (reflection n).continuous ⟨z, hz, rfl⟩
  apply closure_mono _ hi
  rintro w ⟨x, hx, rfl⟩
  change x ∈ reflection n ⁻¹' Wing.domain n m
  rw [reflection_domain]
  exact hx

variable {n : ℕ} {c m : ℝ} (hc : 0 ≤ c) (hm : 0 < m)
  (hRadial : ∀ y : Space n, ‖y‖ ≤ 3 * Real.sqrt n → 4 * excessSum c y ≤ m ^ 2)
  (hn : 0 < n) {E : Space (n + 1) → ℝ} {K : ℝ≥0} (hE : LipschitzWith K E)
  (he : ∀ z, E (reflection n z) = E z)

include he in
/-- The quantitative wing estimate for an actual family of weak eigenfunctions.
The only conditional input is the uniform relative Lipschitz estimate used in
the paper; every barrier and absorption constant is constructed here. -/
theorem wing_bound_explicit (L CL : ℝ) (hL : 0 ≤ L) (hCL : 0 ≤ CL)
    (F : ∀ ell : ℝ, graph (weight hc hm hRadial hn hE ell))
    (lam : ℝ → ℝ) (f : ℝ → Space (n + 1) → ℝ)
    (hF : ∀ ell : ℝ, 0 < ell →
      IsFormEigenfunction (weight hc hm hRadial hn hE ell) (lam ell) (F ell))
    (hlam0 : ∀ ell : ℝ, 0 < ell → 0 ≤ lam ell)
    (hlamL : ∀ᶠ ell : ℝ in atTop, lam ell ≤ L)
    (hf : ∀ ell : ℝ, 0 < ell → ContinuousOn (f ell) (closure (Wing.domain n m)))
    (hrep : ∀ ell : ℝ, 0 < ell →
      scalarMap (weight hc hm hRadial hn hE ell) (F ell)
        =ᵐ[(weight hc hm hRadial hn hE ell).measure] f ell)
    (hLip : ∀ ell : ℝ, 0 < ell → lam ell ≤ L → LipschitzOnWith
      ((CL * maxOn (closure (Wing.domain n m)) (fun z => |f ell z|)).toNNReal)
      (f ell) (closure (Wing.domain n m))) :
    ∃ e : ℝ → ℝ, Tendsto e atTop (𝓝 0) ∧
      ∀ᶠ ell : ℝ in atTop,
        maxOn (closure (Wing.domain n m)) (fun z => |f ell z|) ≤
          (1 + e ell) * maxOn (closure (CorePotential.core n)) (fun z => |f ell z|) := by
  obtain ⟨C, hC, hbarrier⟩ := uniform_wing_barrier hc hm hRadial hn hE he
  let beta : ℝ := 2 * (L + 1) / C
  let e : ℝ → ℝ := wingAbsorptionError m beta CL C
  refine ⟨e, wingAbsorptionError_tendsto m beta CL C, ?_⟩
  have hinv : Tendsto (fun ell : ℝ => (Real.sqrt ell)⁻¹) atTop (𝓝 0) :=
    tendsto_inv_atTop_zero.comp Real.tendsto_sqrt_atTop
  have ha0 : Tendsto (fun ell : ℝ => C / Real.sqrt ell) atTop (𝓝 0) := by
    simpa only [div_eq_mul_inv, mul_zero] using hinv.const_mul C
  have hsmall0 : Tendsto (fun ell : ℝ => beta * length m / Real.sqrt ell) atTop (𝓝 0) := by
    simpa only [div_eq_mul_inv, mul_zero] using hinv.const_mul (beta * length m)
  have ha_event : ∀ᶠ ell : ℝ in atTop, C / Real.sqrt ell < length m :=
    ha0.eventually (Iio_mem_nhds (length_pos hm))
  have hsmall_event : ∀ᶠ ell : ℝ in atTop, beta * length m / Real.sqrt ell < 1 :=
    hsmall0.eventually (Iio_mem_nhds (by norm_num : (0 : ℝ) < 1))
  have htheta_event : ∀ᶠ ell : ℝ in atTop,
      wingAbsorptionTheta m beta CL C ell < 1 :=
    (wingAbsorptionTheta_tendsto m beta CL C).eventually
      (Iio_mem_nhds (by norm_num : (0 : ℝ) < 1))
  filter_upwards [eventually_gt_atTop (0 : ℝ), eventually_gt_atTop L, hlamL,
    ha_event, hsmall_event, htheta_event] with ell hell hellL hlamEll haL hsmall htheta
  let a : ℝ := C / Real.sqrt ell
  let M : ℝ := maxOn (closure (Wing.domain n m)) (fun z => |f ell z|)
  let Mc : ℝ := maxOn (closure (CorePotential.core n)) (fun z => |f ell z|)
  let B : ℝ := wingBarrierFactor m beta ell
  let H : ℝ := Mc + CL * a * M
  have hsqrt : 0 < Real.sqrt ell := Real.sqrt_pos.mpr hell
  have ha : 0 ≤ a := by
    dsimp only [a]
    exact div_nonneg hC.le hsqrt.le
  have haL' : a < length m := by exact haL
  have hbeta : 0 < beta := by
    dsimp only [beta]
    exact div_pos (mul_pos (by norm_num) (by linarith)) hC
  have hlarge : 2 * (L + 1) ≤ beta * C := by
    dsimp only [beta]
    rw [div_mul_cancel₀ _ hC.ne']
  have hsmall' : beta * length m / Real.sqrt ell ≤ 1 := hsmall.le
  have hCa : C / Real.sqrt ell ≤ a := le_rfl
  have hDn : (closure (Wing.domain n m)).Nonempty :=
    (Wing.domain_nonempty hn hm).mono subset_closure
  have hCn : (closure (CorePotential.core n)).Nonempty :=
    (slab_nonempty (by norm_num : (-4 : ℝ) < 4)
      (nonempty_ball.mpr (CoreMarginal.radius_pos hn))).mono subset_closure
  have hfell := hf ell hell
  have hfC : ContinuousOn (f ell) (closure (CorePotential.core n)) :=
    hfell.mono (closure_mono (Wing.core_subset_domain hm))
  have hM0 : 0 ≤ M := by
    obtain ⟨z, hz⟩ := hDn
    have hzle := (DomainBasics.maxOn_isLUB
      (Wing.domain_bounded n m).isCompact_closure
        (show (closure (Wing.domain n m)).Nonempty from ⟨z, hz⟩) hfell.abs).1 ⟨z, hz, rfl⟩
    exact (abs_nonneg (f ell z)).trans hzle
  have hMc0 : 0 ≤ Mc := by
    obtain ⟨z, hz⟩ := hCn
    have hzle := (DomainBasics.maxOn_isLUB
      (Cylinder.slab_bounded isBounded_ball).isCompact_closure
        (show (closure (CorePotential.core n)).Nonempty from ⟨z, hz⟩) hfC.abs).1 ⟨z, hz, rfl⟩
    exact (abs_nonneg (f ell z)).trans hzle
  have hH : 0 ≤ H := by
    dsimp only [H]
    positivity
  have htraceR : ∀ᵐ y ∂volume.restrict (ball (0 : Space n) (2 * Real.sqrt n)),
      |rightEntranceTrace hc hm hRadial hn hE ell ha haL' (F ell) y| ≤ H := by
    have htraceEq := rightEntranceTrace_of_continuous_rep hc hm hRadial hn hE ell ha haL'
      (F ell) hfell (hrep ell hell)
    filter_upwards [htraceEq, ae_restrict_mem isOpen_ball.measurableSet] with y hyeq hy
    rw [hyeq]
    apply transition_abs_le hn hm ha hCL (f ell) hfell (hLip ell hell hlamEll)
    · exact slab_point_mem_closure (by linarith [length_pos hm])
        ⟨by linarith [length_pos hm], by linarith⟩ (subset_closure hy)
    · simp only [coordinate_point, mem_Icc]
      exact ⟨by linarith, le_rfl⟩
  let fr : Space (n + 1) → ℝ := fun z => f ell (reflection n z)
  have hfr : ContinuousOn fr (closure (Wing.domain n m)) :=
    hfell.comp (reflection n).continuous.continuousOn (reflection_maps_closure_domain m)
  have hrepR : scalarMap (weight hc hm hRadial hn hE ell)
      (reflectGraph hc hm hRadial hn hE he ell (F ell))
      =ᵐ[(weight hc hm hRadial hn hE ell).measure] fr := by
    exact (reflectGraph_scalar hc hm hRadial hn hE he ell (F ell)).trans
      ((weight_reflection_preserving hc hm hRadial hn hE he ell).quasiMeasurePreserving.ae_eq
        (hrep ell hell))
  have htraceL : ∀ᵐ y ∂volume.restrict (ball (0 : Space n) (2 * Real.sqrt n)),
      |rightEntranceTrace hc hm hRadial hn hE ell ha haL'
        (reflectGraph hc hm hRadial hn hE he ell (F ell)) y| ≤ H := by
    have htraceEq := rightEntranceTrace_of_continuous_rep hc hm hRadial hn hE ell ha haL'
      (reflectGraph hc hm hRadial hn hE he ell (F ell)) hfr hrepR
    filter_upwards [htraceEq, ae_restrict_mem isOpen_ball.measurableSet] with y hyeq hy
    rw [hyeq]
    change |f ell (point n (-(4 + a), y))| ≤ H
    apply transition_abs_le hn hm ha hCL (f ell) hfell (hLip ell hell hlamEll)
    · exact slab_point_mem_closure (by linarith [length_pos hm])
        ⟨by linarith, by linarith [length_pos hm]⟩ (subset_closure hy)
    · simp only [coordinate_point, mem_Icc]
      constructor <;> linarith
  obtain ⟨_, _, hclosure⟩ := hbarrier ell a (lam ell) L beta H hell ha haL' hL hellL
    hbeta hlarge hsmall' hCa (hlam0 ell hell) hlamEll hH (F ell) (hF ell hell)
    htraceR htraceL
  obtain ⟨hright, hleft⟩ := hclosure (f ell) hfell (hrep ell hell)
  have hineq := wing_max_absorption_inequality hn hm hell ha haL' hbeta.le hCL
    (f ell) hfell (hLip ell hell hlamEll) hright hleft
  have hB0 : 0 ≤ B := by
    dsimp only [B, wingBarrierFactor]
    have ht : 0 ≤ beta * length m / Real.sqrt ell :=
      div_nonneg (mul_nonneg hbeta.le (length_pos hm).le) hsqrt.le
    linarith
  have ht0 : 0 ≤ CL * a := mul_nonneg hCL ha
  have habsorb := absorb_maximum hM0 hB0 ht0
    (show B * (CL * a) < 1 by
      dsimp only [B, a]
      simpa only [wingAbsorptionTheta, div_eq_mul_inv, mul_assoc] using htheta)
    (show M ≤ B * (Mc + (CL * a) * M) by
      dsimp only [M, Mc, B, H] at hineq ⊢
      simpa only [wingBarrierFactor, mul_assoc] using hineq)
  change M ≤ (1 + e ell) * Mc
  calc
    M ≤ B / (1 - B * (CL * a)) * Mc := habsorb
    _ = (1 + e ell) * Mc := by
      congr 1
      dsimp only [e, wingAbsorptionError, B, a]
      rw [show wingAbsorptionTheta m beta CL C ell =
        wingBarrierFactor m beta ell * (CL * (C / Real.sqrt ell)) by
          simp only [wingAbsorptionTheta, div_eq_mul_inv]
          ring]
      ring

end HotSpots.Wing
