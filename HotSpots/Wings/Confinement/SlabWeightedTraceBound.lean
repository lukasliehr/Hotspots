import HotSpots.Wings.Confinement.ContinuousWeightSquare

/-! The exact two-face weighted trace bound, retaining the axial component. -/

noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 800000
open MeasureTheory Set Filter

namespace HotSpots.Cylinder

theorem slab_weighted_trace_bound {n : ℕ} {A wm wp : ℝ} {B : Set (Space n)}
    (hA : 0 < A) (ho : IsOpen B) (hb : Bornology.IsBounded B) (hc : Convex ℝ B) (hn : B.Nonempty)
    {w : Space (n + 1) → ℝ} (hw : ContinuousOn w (closure (slab (-A) A B)))
    (hwm : 0 < wm) (hbounds : ∀ z ∈ closure (slab (-A) A B), wm ≤ w z ∧ w z ≤ wp)
    (u : Sobolev.graph (slab (-A) A B)) :
    (∫ y in B, w (point n (-A, y)) * slabTrace (neg_lt_self hA) ho hb hc hn false u y ^ 2) +
      (∫ y in B, w (point n (A, y)) * slabTrace (neg_lt_self hA) ho hb hc hn true u y ^ 2) ≤
      (wp / wm) * ((2 / A) * (∫ z in slab (-A) A B, w z * Sobolev.scalarMap _ u z ^ 2) +
        (8 * A) * ∫ z in slab (-A) A B, w z * axial n (Sobolev.gradientMap _ u z) ^ 2) := by
  have hwp : 0 ≤ wp := by
    obtain ⟨y, hy⟩ := hn
    exact hwm.le.trans ((hbounds _ (slab_point_mem_closure (neg_lt_self hA)
      ⟨neg_le_self hA.le, le_rfl⟩ (subset_closure hy))).1.trans
      (hbounds _ (slab_point_mem_closure (neg_lt_self hA) ⟨neg_le_self hA.le, le_rfl⟩ (subset_closure hy))).2)
  have ht (right : Bool) :
      (∫ y in B, w (point n (slabEndpoint (-A) A right, y)) *
        slabTrace (neg_lt_self hA) ho hb hc hn right u y ^ 2) ≤
        wp * ((1 / A) * (∫ z in slab (-A) A B, Sobolev.scalarMap _ u z ^ 2) +
          (4 * A) * ∫ z in slab (-A) A B, axial n (Sobolev.gradientMap _ u z) ^ 2) := by
    have hend : slabEndpoint (-A) A right ∈ Icc (-A) A := by
      cases right <;> simp only [slabEndpoint, Bool.false_eq_true, ↓reduceIte]
      all_goals exact ⟨by linarith, by linarith⟩
    have hcw : ContinuousOn (fun y => w (point n (slabEndpoint (-A) A right, y))) (closure B) :=
      hw.comp ((point n).continuous.comp (continuous_const.prodMk continuous_id)).continuousOn
        (fun y hy => slab_point_mem_closure (neg_lt_self hA) hend hy)
    have hi := continuous_weight_square_integrable ho hb hcw (Lp.memLp (slabTrace (neg_lt_self hA) ho hb hc hn right u))
    calc
      _ ≤ wp * ∫ y in B, slabTrace (neg_lt_self hA) ho hb hc hn right u y ^ 2 := by
        rw [← integral_const_mul]
        apply setIntegral_mono_on hi ((Lp.memLp _).integrable_sq.const_mul wp) ho.measurableSet
        intro y hy
        exact mul_le_mul_of_nonneg_right (hbounds _ (slab_point_mem_closure (neg_lt_self hA) hend (subset_closure hy))).2 (sq_nonneg _)
      _ ≤ _ := mul_le_mul_of_nonneg_left (by
        have h := slabTrace_component_bound (neg_lt_self hA) ho hb hc hn right u
        rw [show 2 / (A - -A) = 1 / A by field_simp; ring,
          show 2 * (A - -A) = 4 * A by ring] at h
        exact h) hwp
  have hsum := add_le_add (ht false) (ht true)
  have hf := Lp.memLp (Sobolev.scalarMap _ u)
  have hg := (axial n).comp_memLp' (Lp.memLp (Sobolev.gradientMap _ u))
  have hlow (f : Space (n + 1) → ℝ) (hf : MemLp f 2 (volume.restrict (slab (-A) A B))) :
      (∫ z in slab (-A) A B, f z ^ 2) ≤ (∫ z in slab (-A) A B, w z * f z ^ 2) / wm := by
    apply (le_div_iff₀ hwm).mpr
    rw [mul_comm, ← integral_const_mul]
    apply setIntegral_mono_on (hf.integrable_sq.const_mul wm)
      (continuous_weight_square_integrable (slab_open ho) (slab_bounded hb) hw hf) (slab_open ho).measurableSet
    intro z hz
    exact mul_le_mul_of_nonneg_right (hbounds z (subset_closure hz)).1 (sq_nonneg _)
  calc
    _ ≤ wp * ((2 / A) * (∫ z in slab (-A) A B, Sobolev.scalarMap _ u z ^ 2) +
        (8 * A) * ∫ z in slab (-A) A B, axial n (Sobolev.gradientMap _ u z) ^ 2) := by
      convert hsum using 1 <;> first | rfl | ring
    _ ≤ wp * ((2 / A) * ((∫ z in slab (-A) A B, w z * Sobolev.scalarMap _ u z ^ 2) / wm) +
        (8 * A) * ((∫ z in slab (-A) A B, w z * axial n (Sobolev.gradientMap _ u z) ^ 2) / wm)) := by
      apply mul_le_mul_of_nonneg_left _ hwp
      exact add_le_add (mul_le_mul_of_nonneg_left (hlow _ hf) (div_nonneg (by norm_num) hA.le))
        (mul_le_mul_of_nonneg_left (hlow _ hg) (by positivity))
    _ = _ := by ring

end HotSpots.Cylinder
