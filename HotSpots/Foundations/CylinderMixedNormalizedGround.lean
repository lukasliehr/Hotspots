import HotSpots.Foundations.CylinderOddHeatLipschitz
import HotSpots.Foundations.GroundSimpleApplications
import HotSpots.Foundations.ClosureOrderBounds

/-! Existence of an actual continuous mixed ground state with signed maximum one. -/
noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 800000
open MeasureTheory Set Filter
namespace HotSpots.Cylinder
open WeightedSobolev
variable {n : ℕ} {A : ℝ} {B : Set (Space n)} (hA : 0 < A) (ho : IsOpen B)
  (hb : Bornology.IsBounded B) (hc : Convex ℝ B) (hn : B.Nonempty)
  (W : Weight (slab (-A) A B))

theorem normalize_mixed_representative (V : Weight (domain A B)) {ev : ℝ}
    (v : mixedSpace hA ho hb hc hn V)
    (hv : Variational.IsEigenfunction (V := mixedSpace hA ho hb hc hn V) (H := ScalarL2 V)
      (mixedInclusion hA ho hb hc hn V) ev v)
    (hp : ∀ᵐ z ∂V.measure, 0 < scalarMap V v.val z)
    (f : Space (n + 1) → ℝ) (hfc : ContinuousOn f (closure (domain A B)))
    (he : scalarMap V v.val =ᵐ[V.measure] f) :
    ∃ u : mixedSpace hA ho hb hc hn V, ∃ g : Space (n + 1) → ℝ,
      (∀ w : mixedSpace hA ho hb hc hn V,
        energy V u.val w.val = ev * inner ℝ (scalarMap V u.val) (scalarMap V w.val)) ∧
      ContinuousOn g (closure (domain A B)) ∧ scalarMap V u.val =ᵐ[V.measure] g ∧
      maxOn (closure (domain A B)) g = 1 ∧ (∀ z ∈ closure (domain A B), 0 ≤ g z) := by
  have hfn : ∀ z ∈ closure (domain A B), 0 ≤ f z :=
    StatementAudit.closure_nonneg_of_ae (domain_open ho) hfc (V.ae_iff.mp (by
      filter_upwards [he, hp] with z hz hpos
      rw [← hz]
      exact hpos.le))
  let M := maxOn (closure (domain A B)) f
  have hcompact : IsCompact (closure (domain A B)) := (domain_bounded hb).isCompact_closure
  have hnonempty : (closure (domain A B)).Nonempty := (domain_nonempty hA hn).mono subset_closure
  have hmax : ∀ z ∈ closure (domain A B), f z ≤ M :=
    fun z hz => (StatementAudit.maxOn_isLUB hcompact hnonempty hfc).1 ⟨z, hz, rfl⟩
  have hM : 0 < M := by
    by_contra! hh
    apply hv.1
    apply Lp.ext
    filter_upwards [he, hp, V.ae_iff.mpr (ae_restrict_mem (domain_open ho).measurableSet),
      Lp.coeFn_zero ℝ 2 V.measure] with z hz hpz hdz hzero
    have hle := (hmax z (subset_closure hdz)).trans hh
    have hcontr : False := by linarith
    exact hcontr.elim
  let u : mixedSpace hA ho hb hc hn V := M⁻¹ • v
  let g : Space (n + 1) → ℝ := fun z => M⁻¹ * f z
  have hgc : ContinuousOn g (closure (domain A B)) := continuousOn_const.mul hfc
  have hgr : scalarMap V u.val =ᵐ[V.measure] g := by
    change scalarMap V (M⁻¹ • v.val) =ᵐ[V.measure] g
    rw [map_smul]
    filter_upwards [Lp.coeFn_smul M⁻¹ (scalarMap V v.val), he] with z hz hez
    rw [hz]
    change M⁻¹ * scalarMap V v.val z = M⁻¹ * f z
    rw [hez]
  refine ⟨u, g, ?_, hgc, hgr, ?_, ?_⟩
  · intro w
    have hh : energy V v.val w.val = ev * inner ℝ (scalarMap V v.val) (scalarMap V w.val) :=
      (mixed_variational_energy hA ho hb hc hn V v w).symm.trans (hv.2 w)
    change energy V (M⁻¹ • v.val) w.val = ev *
      inner ℝ (scalarMap V (M⁻¹ • v.val)) (scalarMap V w.val)
    have hE : energy V (M⁻¹ • v.val) w.val = M⁻¹ * energy V v.val w.val := by
      simp only [energy, map_smul, real_inner_smul_left]
    rw [hE, map_smul, real_inner_smul_left, hh]
    ring
  · have hub : ∀ z ∈ closure (domain A B), g z ≤ 1 := by
      intro z hz
      change M⁻¹ * f z ≤ 1
      calc
        _ ≤ M⁻¹ * M := mul_le_mul_of_nonneg_left (hmax z hz) (inv_nonneg.mpr hM.le)
        _ = 1 := inv_mul_cancel₀ hM.ne'
    obtain ⟨z, hz, hez⟩ := StatementAudit.maxOn_attained hcompact hnonempty hfc
    have hez' : g z = 1 := by change M⁻¹ * f z = 1; rw [hez]; exact inv_mul_cancel₀ hM.ne'
    have hlub := StatementAudit.maxOn_isLUB hcompact hnonempty hgc
    apply le_antisymm (hlub.2 (by rintro _ ⟨x, hx, rfl⟩; exact hub x hx))
    exact hez' ▸ hlub.1 ⟨z, hz, rfl⟩
  · intro z hz
    exact mul_nonneg (inv_nonneg.mpr hM.le) (hfn z hz)

theorem continuous_normalized_mixed_ground
    (hsym : (fun z => W.density (reflection n z)) =ᵐ[volume.restrict (slab (-A) A B)] W.density)
    {U : Space (n + 1) → ℝ} {L : NNReal} (hL : LipschitzOnWith L U (slab (-A) A B))
    (hUc : ConvexOn ℝ (slab (-A) A B) U)
    (hw : ∀ᵐ z ∂volume.restrict (slab (-A) A B), (W.density z : ℝ) = Real.exp (-U z)) :
    ∃ u : mixedSpace hA ho hb hc hn (positiveWeight hA W), ∃ f : Space (n + 1) → ℝ,
      (∀ v : mixedSpace hA ho hb hc hn (positiveWeight hA W),
        energy (positiveWeight hA W) u.val v.val =
          mixedValue hA ho hb hc hn (positiveWeight hA W) 0 *
            inner ℝ (scalarMap (positiveWeight hA W) u.val) (scalarMap (positiveWeight hA W) v.val)) ∧
      ContinuousOn f (closure (domain A B)) ∧
      scalarMap (positiveWeight hA W) u.val =ᵐ[(positiveWeight hA W).measure] f ∧
      maxOn (closure (domain A B)) f = 1 ∧
      (∀ z ∈ closure (domain A B), 0 ≤ f z) := by
  let V := positiveWeight hA W
  obtain ⟨v, hv, hp, _⟩ := mixed_ground_positive_simple hA ho hb hc hn V
  have heig := (weightedOddExtension_eigen_iff hA ho hb hc hn W hsym v).mpr hv
  obtain ⟨⟨f, hf, _, hrep⟩, _⟩ := actual_neumann_eigen_gradient W (Nat.succ_pos n)
    (slab_open ho) (slab_bounded hb) (slab_convex hc) (slab_nonempty (by linarith) hn)
    hL hUc hw (mixed_ground_positive hA ho hb hc hn V) heig
  have hsub : closure (domain A B) ⊆ closure (slab (-A) A B) :=
    closure_mono (slab_mono (a := 0) (b := A) (c := -A) (e := A) (by linarith) le_rfl)
  have hfc : ContinuousOn f (closure (domain A B)) := hf.continuousOn.mono hsub
  have he : scalarMap V v.val =ᵐ[V.measure] f :=
    (weightedOddExtension_scalar_right hA ho hb hc hn V W v).symm.trans
      ((positiveWeight_ac hA ho W).ae_eq hrep)
  exact normalize_mixed_representative hA ho hb hc hn V v hv hp f hfc he

end HotSpots.Cylinder
