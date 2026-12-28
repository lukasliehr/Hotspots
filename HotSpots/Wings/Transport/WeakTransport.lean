import HotSpots.Core.Interval.IntervalODEStability
import Mathlib.Analysis.ODE.ExistUnique

/-! A bounded globally Lipschitz autonomous vector field has a flow on
every finite nonnegative time interval.  Mathlib's Picard--Lindelöf
construction is itself the uniform Picard iteration on the complete space of
continuous curves; here boundedness makes its interval of existence as long
as desired. -/

noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 1000000
open Set Filter Metric
open scoped Topology NNReal

namespace HotSpots.WeakTransport

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]

/-- Uniqueness and the sharp exponential dependence on initial data for
autonomous Lipschitz trajectories on a compact interval. -/
theorem trajectory_dist_le {b : E → E} {K : ℝ≥0} (hb : LipschitzWith K b)
    {T : ℝ} {f g : ℝ → E}
    (hf : ContinuousOn f (Icc 0 T)) (hg : ContinuousOn g (Icc 0 T))
    (hdf : ∀ t ∈ Icc 0 T, HasDerivWithinAt f (b (f t)) (Icc 0 T) t)
    (hdg : ∀ t ∈ Icc 0 T, HasDerivWithinAt g (b (g t)) (Icc 0 T) t) :
    ∀ t ∈ Icc 0 T,
      dist (f t) (g t) ≤ dist (f 0) (g 0) * Real.exp ((K : ℝ) * t) := by
  intro t ht
  have hdf' : ∀ s ∈ Ico 0 T, HasDerivWithinAt f (b (f s)) (Ici s) s := by
    intro s hs
    exact (hdf s (Ico_subset_Icc_self hs)).mono_of_mem_nhdsWithin
      (mem_of_superset (Icc_mem_nhdsGE hs.2) (Icc_subset_Icc hs.1 le_rfl))
  have hdg' : ∀ s ∈ Ico 0 T, HasDerivWithinAt g (b (g s)) (Ici s) s := by
    intro s hs
    exact (hdg s (Ico_subset_Icc_self hs)).mono_of_mem_nhdsWithin
      (mem_of_superset (Icc_mem_nhdsGE hs.2) (Icc_subset_Icc hs.1 le_rfl))
  simpa only [sub_zero] using
    dist_le_of_trajectories_ODE (v := fun _ => b) (K := K)
      (fun _ => hb) hf hdf' hg hdg' le_rfl t ht

theorem trajectory_eq {b : E → E} {K : ℝ≥0} (hb : LipschitzWith K b)
    {T : ℝ} {f g : ℝ → E}
    (hf : ContinuousOn f (Icc 0 T)) (hg : ContinuousOn g (Icc 0 T))
    (hdf : ∀ t ∈ Icc 0 T, HasDerivWithinAt f (b (f t)) (Icc 0 T) t)
    (hdg : ∀ t ∈ Icc 0 T, HasDerivWithinAt g (b (g t)) (Icc 0 T) t)
    (h0 : f 0 = g 0) : EqOn f g (Icc 0 T) := by
  intro t ht
  apply dist_eq_zero.mp
  have h := trajectory_dist_le hb hf hg hdf hdg t ht
  rw [h0, dist_self, zero_mul] at h
  exact le_antisymm h (dist_nonneg.trans_eq rfl)

/-- Picard--Lindelöf data on an arbitrary interval `[0,T]`.  The radius is
`M*T`, so the bounded vector field cannot leave the ball in the allotted
time. -/
theorem isPicardLindelof_on_Icc {b : E → E} {K M : ℝ≥0}
    (hb : LipschitzWith K b) (hM : ∀ x, ‖b x‖ ≤ M)
    (T : ℝ≥0) (y : E) :
    IsPicardLindelof (fun _ : ℝ => b) (⟨0, by simp⟩ : Icc (0 : ℝ) T)
      y (M * T) 0 M K := by
  refine
    { lipschitzOnWith := fun _ _ => hb.lipschitzOnWith
      continuousOn := fun _ _ => continuousOn_const
      norm_le := fun _ _ x _ => hM x
      mul_max_le := ?_ }
  simp

/-- A solution from every initial point, all obtained with the same Picard
construction and step estimates. -/
theorem exists_trajectories_on_Icc {b : E → E} {K M : ℝ≥0}
    (hb : LipschitzWith K b) (hM : ∀ x, ‖b x‖ ≤ M) (T : ℝ≥0) :
    ∃ G : E → ℝ → E, ∀ y,
      G y 0 = y ∧
      ∀ t ∈ Icc (0 : ℝ) T,
        HasDerivWithinAt (G y) (b (G y t)) (Icc (0 : ℝ) T) t := by
  have hex (y : E) :=
    (isPicardLindelof_on_Icc hb hM T y).exists_eq_forall_mem_Icc_hasDerivWithinAt₀
  choose G hG0 hG using hex
  exact ⟨G, fun y => ⟨hG0 y, hG y⟩⟩

/-- A formulation retaining the quantitative constants. -/
structure BoundedFiniteFlow (b : E → E) (K M : ℝ≥0) (T : ℝ) where
  toFun : ℝ → E → E
  initial : ∀ y, toFun 0 y = y
  hasDeriv : ∀ y t, t ∈ Icc 0 T →
    HasDerivWithinAt (fun s => toFun s y) (b (toFun t y)) (Icc 0 T) t
  integral_eq : ∀ y t, t ∈ Icc 0 T →
    toFun t y = y + ∫ s in (0 : ℝ)..t, b (toFun s y)
  composition : ∀ y s t, 0 ≤ s → 0 ≤ t → s + t ≤ T →
    toFun (s + t) y = toFun t (toFun s y)
  initial_dist : ∀ y z t, t ∈ Icc 0 T →
    dist (toFun t y) (toFun t z) ≤
      dist y z * Real.exp ((K : ℝ) * t)
  time_dist : ∀ y s t, s ∈ Icc 0 T → t ∈ Icc 0 T →
    dist (toFun t y) (toFun s y) ≤ (M : ℝ) * |t - s|
  joint_dist : ∀ y z s t, s ∈ Icc 0 T → t ∈ Icc 0 T →
    dist (toFun t y) (toFun s z) ≤
      (M : ℝ) * |t - s| + Real.exp ((K : ℝ) * T) * dist y z

/-- The bounded Picard construction supplies the full autonomous flow package
on every prescribed finite interval. -/
noncomputable def boundedFiniteFlow {b : E → E} {K M : ℝ≥0}
    (hb : LipschitzWith K b) (hM : ∀ x, ‖b x‖ ≤ M)
    {T : ℝ} (hT : 0 ≤ T) : BoundedFiniteFlow b K M T := by
  let Tn : ℝ≥0 := ⟨T, hT⟩
  let G : E → ℝ → E := Classical.choose (exists_trajectories_on_Icc hb hM Tn)
  have hG : ∀ y, G y 0 = y ∧ ∀ t ∈ Icc (0 : ℝ) Tn,
      HasDerivWithinAt (G y) (b (G y t)) (Icc (0 : ℝ) Tn) t :=
    Classical.choose_spec (exists_trajectories_on_Icc hb hM Tn)
  change ∀ y, G y 0 = y ∧ ∀ t ∈ Icc (0 : ℝ) T,
      HasDerivWithinAt (G y) (b (G y t)) (Icc (0 : ℝ) T) t at hG
  have hder (y : E) : ∀ t ∈ Icc (0 : ℝ) T,
      HasDerivWithinAt (G y) (b (G y t)) (Icc (0 : ℝ) T) t := by
    exact (hG y).2
  have hcont (y : E) : ContinuousOn (G y) (Icc (0 : ℝ) T) :=
    HasDerivWithinAt.continuousOn (hder y)
  have hintegral (y : E) (t : ℝ) (ht : t ∈ Icc (0 : ℝ) T) :
      G y t = y + ∫ s in (0 : ℝ)..t, b (G y s) := by
    have hsub : Icc (0 : ℝ) t ⊆ Icc (0 : ℝ) T :=
      Icc_subset_Icc le_rfl ht.2
    have hc := (hcont y).mono hsub
    have hbc : ContinuousOn (fun s => b (G y s)) (Icc (0 : ℝ) t) :=
      hb.continuous.comp_continuousOn hc
    have hbcu : ContinuousOn (fun s => b (G y s)) (uIcc (0 : ℝ) t) := by
      simpa only [uIcc_of_le ht.1] using hbc
    have hdright : ∀ s ∈ Ioo (0 : ℝ) t,
        HasDerivWithinAt (G y) (b (G y s)) (Ioi s) s := by
      intro s hs
      have hsT : s < T := hs.2.trans_le ht.2
      exact (hder y s ⟨hs.1.le, hsT.le⟩).hasDerivAt
        (Icc_mem_nhds hs.1 hsT) |>.hasDerivWithinAt
    have hFTC := intervalIntegral.integral_eq_sub_of_hasDeriv_right_of_le
      ht.1 hc hdright hbcu.intervalIntegrable
    rw [hFTC, (hG y).1]
    abel
  have hspace (y z : E) (t : ℝ) (ht : t ∈ Icc (0 : ℝ) T) :
      dist (G y t) (G z t) ≤
        dist y z * Real.exp ((K : ℝ) * t) := by
    simpa only [(hG y).1, (hG z).1] using
      trajectory_dist_le hb (hcont y) (hcont z) (hder y) (hder z) t ht
  have htime (y : E) (s t : ℝ) (hs : s ∈ Icc (0 : ℝ) T)
      (ht : t ∈ Icc (0 : ℝ) T) :
      dist (G y t) (G y s) ≤ (M : ℝ) * |t - s| := by
    have hmvt := (convex_Icc (0 : ℝ) T).norm_image_sub_le_of_norm_hasDerivWithin_le
      (hder y) (fun r _ => hM (G y r)) hs ht
    simpa only [dist_eq_norm, Real.norm_eq_abs] using hmvt
  have hcomp (y : E) (s t : ℝ) (hs : 0 ≤ s) (ht : 0 ≤ t)
      (hst : s + t ≤ T) : G y (s + t) = G (G y s) t := by
    have htT : t ≤ T := by linarith
    have hmap : MapsTo (fun r : ℝ => s + r) (Icc 0 t) (Icc 0 T) := by
      intro r hr
      constructor <;> linarith [hr.1, hr.2]
    have hleftDer : ∀ r ∈ Icc (0 : ℝ) t,
        HasDerivWithinAt (fun q => G y (s + q)) (b (G y (s + r))) (Icc 0 t) r := by
      intro r hr
      have hshift : HasDerivWithinAt (fun q : ℝ => s + q) 1 (Icc 0 t) r := by
        exact ((hasDerivAt_id r).const_add s).hasDerivWithinAt
      simpa only [one_smul, Function.comp_def] using
        (hder y (s + r) (hmap hr)).scomp r hshift hmap
    have hrightDer : ∀ r ∈ Icc (0 : ℝ) t,
        HasDerivWithinAt (G (G y s)) (b (G (G y s) r)) (Icc 0 t) r := by
      intro r hr
      exact (hder (G y s) r ⟨hr.1, hr.2.trans htT⟩).mono
        (Icc_subset_Icc le_rfl htT)
    have hleftCont : ContinuousOn (fun r => G y (s + r)) (Icc 0 t) :=
      (hcont y).comp (continuousOn_const.add continuousOn_id) hmap
    have hrightCont : ContinuousOn (G (G y s)) (Icc 0 t) :=
      (hcont (G y s)).mono (Icc_subset_Icc le_rfl htT)
    have heq : EqOn (fun r => G y (s + r)) (G (G y s)) (Icc 0 t) :=
      trajectory_eq hb hleftCont hrightCont hleftDer hrightDer
        (by simpa only [add_zero] using (hG (G y s)).1.symm)
    exact heq ⟨ht, le_rfl⟩
  refine
    { toFun := fun t y => G y t
      initial := fun y => (hG y).1
      hasDeriv := fun y t ht => hder y t ht
      integral_eq := hintegral
      composition := hcomp
      initial_dist := hspace
      time_dist := htime
      joint_dist := ?_ }
  intro y z s t hs ht
  calc
    dist (G y t) (G z s) ≤ dist (G y t) (G y s) + dist (G y s) (G z s) :=
      dist_triangle _ _ _
    _ ≤ (M : ℝ) * |t - s| + dist y z * Real.exp ((K : ℝ) * s) :=
      add_le_add (htime y s t hs ht) (hspace y z s hs)
    _ = (M : ℝ) * |t - s| + Real.exp ((K : ℝ) * s) * dist y z := by ring
    _ ≤ (M : ℝ) * |t - s| + Real.exp ((K : ℝ) * T) * dist y z :=
      add_le_add le_rfl
        (mul_le_mul_of_nonneg_right
          (Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left hs.2 K.coe_nonneg)) dist_nonneg)
    _ = (M : ℝ) * |t - s| + Real.exp ((K : ℝ) * T) * dist y z := by ring

/-- Compact-interval uniqueness for a nonautonomous linear equation.  This is
the same Gronwall argument used to identify the Picard flow. -/
theorem linear_eq_of_initial {B : ℝ → E →L[ℝ] E} {a c : ℝ} {f g : ℝ → E}
    (hB : ContinuousOn B (Icc a c)) (hf : ContinuousOn f (Icc a c))
    (hg : ContinuousOn g (Icc a c))
    (hdf : ∀ t ∈ Icc a c, HasDerivWithinAt f (B t (f t)) (Icc a c) t)
    (hdg : ∀ t ∈ Icc a c, HasDerivWithinAt g (B t (g t)) (Icc a c) t)
    (h0 : f a = g a) : EqOn f g (Icc a c) :=
  HotSpots.IntervalODE.eq_of_initial hB hf hg hdf hdg h0

end HotSpots.WeakTransport
