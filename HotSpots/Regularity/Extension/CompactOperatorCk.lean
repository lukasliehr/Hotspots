import HotSpots.Regularity.Extension.CompactArrayCkLimit

/-! Compactly supported finite weak arrays obtained by a bounded linear map
have a bounded linear C^k realization, for any normed input space. -/
noncomputable section
set_option autoImplicit false
open MeasureTheory Set Filter
open scoped ContDiff

namespace HotSpots.WeakArray
variable {d k : ℕ} {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]

structure CkRealization (A : X →L[ℝ] graph (univ : Set (Space d)) (d + k)) where
  value : X →ₗ[ℝ] (Space d → ℝ)
  regular : ∀ u, ContDiff ℝ k (value u)
  agreement : ∀ u, value u =ᵐ[volume.restrict univ] scalarMap univ (d + k) (A u)
  bound : ℝ
  bound_nonneg : 0 ≤ bound
  derivative_bound : ∀ u (w : List (Fin d)), w.length ≤ k → ∀ x,
    ‖iteratedPartial (value u) w x‖ ≤ bound * ‖u‖
  compact : ∀ u, HasCompactSupport (value u)

private theorem continuous_eq_of_global_ae {F G : Space d → ℝ}
    (hF : Continuous F) (hG : Continuous G)
    (he : F =ᵐ[volume.restrict (univ : Set (Space d))] G) : F = G := by
  funext x
  exact Measure.eqOn_open_of_ae_eq he isOpen_univ hF.continuousOn hG.continuousOn (mem_univ x)

theorem compact_operator_ck (A : X →L[ℝ] graph (univ : Set (Space d)) (d + k))
    {K : Set (Space d)} (hK : IsCompact K)
    (hzero : ∀ u, ∀ᵐ x ∂volume.restrict univ, x ∉ K → scalarMap univ (d + k) (A u) x = 0) :
    Nonempty (CkRealization A) := by
  obtain ⟨C, hC, hreal⟩ := compact_array_ck_limit hK k
  choose F hFcd hFae hFbound hFcompact using fun u => hreal (A u) (hzero u)
  have hadd (u v : X) : F (u + v) = F u + F v := by
    apply continuous_eq_of_global_ae (hFcd (u + v)).continuous ((hFcd u).continuous.add (hFcd v).continuous)
    have hclasses : scalarMap univ (d + k) (A (u + v)) =
        scalarMap univ (d + k) (A u) + scalarMap univ (d + k) (A v) := by rw [map_add, map_add]
    filter_upwards [hFae (u + v), hFae u, hFae v,
      Lp.coeFn_add (scalarMap univ (d + k) (A u)) (scalarMap univ (d + k) (A v))]
      with x hsum hu hv hc
    simpa only [Pi.add_apply] using hsum.trans ((congrArg (fun f : WeakPartial.Scalar univ => f x) hclasses).trans (hc.trans (congrArg₂ (· + ·) hu hv).symm))
  have hsmul (t : ℝ) (u : X) : F (t • u) = t • F u := by
    apply continuous_eq_of_global_ae (hFcd (t • u)).continuous (continuous_const.smul (hFcd u).continuous)
    have hclasses : scalarMap univ (d + k) (A (t • u)) =
        t • scalarMap univ (d + k) (A u) := by rw [map_smul, map_smul]
    filter_upwards [hFae (t • u), hFae u, Lp.coeFn_smul t (scalarMap univ (d + k) (A u))]
      with x hsm hu hc
    simpa only [Pi.smul_apply] using! hsm.trans ((congrArg (fun f : WeakPartial.Scalar univ => f x) hclasses).trans (hc.trans (congrArg (t • ·) hu).symm))
  let L : X →ₗ[ℝ] (Space d → ℝ) :=
    { toFun := F, map_add' := hadd, map_smul' := hsmul }
  refine ⟨{ value := L
            regular := hFcd
            agreement := ?_
            bound := C * ‖A‖
            bound_nonneg := mul_nonneg hC (norm_nonneg A)
            derivative_bound := ?_
            compact := hFcompact }⟩
  · exact hFae
  · intro u w hw x
    exact (hFbound u w hw).2 x |>.trans (by
      calc C * ‖A u‖ ≤ C * (‖A‖ * ‖u‖) := mul_le_mul_of_nonneg_left (A.le_opNorm u) hC
        _ = (C * ‖A‖) * ‖u‖ := (mul_assoc _ _ _).symm)

end HotSpots.WeakArray
