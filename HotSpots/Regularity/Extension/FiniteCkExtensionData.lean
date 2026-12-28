import HotSpots.Regularity.Extension.CompactArrayCkLimit
import HotSpots.Regularity.Extension.CompactFiniteExtensionData
import HotSpots.Regularity.Extension.FiniteTruncationOperator

/-! Bounded linear C^k extension is expressed by its actual linear value map
and a uniform bound for every coordinate derivative through order k. -/
noncomputable section
set_option autoImplicit false
open MeasureTheory Set Filter
open scoped ContDiff

namespace HotSpots.WeakArray
variable {d : ℕ} {D S : Set (Space d)}

structure CkExtensionData (D S : Set (Space d)) (k : ℕ) (m : ℕ := d + k) where
  value : graph D m →ₗ[ℝ] (Space d → ℝ)
  regular : ∀ u, ContDiff ℝ k (value u)
  agreement : ∀ u, value u =ᵐ[volume.restrict S] scalarMap D m u
  bound : ℝ
  bound_nonneg : 0 ≤ bound
  derivative_bound : ∀ u (w : List (Fin d)), w.length ≤ k → ∀ x, ‖iteratedPartial (value u) w x‖ ≤ bound * ‖u‖
  compact : ∀ u, HasCompactSupport (value u)

theorem continuous_eq_of_ae {F G : Space d → ℝ} (hF : Continuous F) (hG : Continuous G)
    (he : F =ᵐ[volume.restrict (univ : Set (Space d))] G) : F = G := by
  funext x
  exact Measure.eqOn_open_of_ae_eq he isOpen_univ hF.continuousOn hG.continuousOn (mem_univ x)

theorem CompactExtensionData.exists_ck (k : ℕ) (E : CompactExtensionData D S (d + k)) :
    Nonempty (CkExtensionData D S k) := by
  obtain ⟨C, hC, hreal⟩ := compact_array_ck_limit E.support_compact k
  choose F hFcd hFae hFbound hFcompact using fun u => hreal (E.operator u) (E.vanishes u)
  have hadd (u v : graph D (d + k)) : F (u + v) = F u + F v := by
    apply continuous_eq_of_ae (hFcd (u + v)).continuous ((hFcd u).continuous.add (hFcd v).continuous)
    have hclasses : scalarMap univ (d + k) (E.operator (u + v)) =
        scalarMap univ (d + k) (E.operator u) + scalarMap univ (d + k) (E.operator v) := by rw [map_add, map_add]
    filter_upwards [hFae (u + v), hFae u, hFae v,
      Lp.coeFn_add (scalarMap univ (d + k) (E.operator u)) (scalarMap univ (d + k) (E.operator v))]
      with x hsum hu hv hc
    simpa only [Pi.add_apply] using hsum.trans ((congrArg (fun f : WeakPartial.Scalar univ => f x) hclasses).trans (hc.trans (congrArg₂ (· + ·) hu hv).symm))
  have hsmul (t : ℝ) (u : graph D (d + k)) : F (t • u) = t • F u := by
    apply continuous_eq_of_ae (hFcd (t • u)).continuous (continuous_const.smul (hFcd u).continuous)
    have hclasses : scalarMap univ (d + k) (E.operator (t • u)) =
        t • scalarMap univ (d + k) (E.operator u) := by rw [map_smul, map_smul]
    filter_upwards [hFae (t • u), hFae u, Lp.coeFn_smul t (scalarMap univ (d + k) (E.operator u))]
      with x hsm hu hc
    simpa only [Pi.smul_apply] using! hsm.trans ((congrArg (fun f : WeakPartial.Scalar univ => f x) hclasses).trans (hc.trans (congrArg (t • ·) hu).symm))
  let L : graph D (d + k) →ₗ[ℝ] (Space d → ℝ) :=
    { toFun := F, map_add' := hadd, map_smul' := hsmul }
  refine ⟨{ value := L
            regular := hFcd
            agreement := ?_
            bound := C * ‖E.operator‖
            bound_nonneg := mul_nonneg hC (norm_nonneg E.operator)
            derivative_bound := ?_
            compact := hFcompact }⟩
  · intro u
    filter_upwards [ae_restrict_of_ae_restrict_of_subset (subset_univ S) (hFae u), E.agreement u] with x h₁ h₂
    exact h₁.trans h₂
  · intro u w hw x
    exact (hFbound u w hw).2 x |>.trans (by
      calc C * ‖E.operator u‖ ≤ C * (‖E.operator‖ * ‖u‖) := mul_le_mul_of_nonneg_left (E.operator.le_opNorm u) hC
        _ = (C * ‖E.operator‖) * ‖u‖ := (mul_assoc _ _ _).symm)

end HotSpots.WeakArray
