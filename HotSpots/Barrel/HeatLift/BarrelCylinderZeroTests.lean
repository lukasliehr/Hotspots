import HotSpots.Barrel.OuterTrace.BarrelOuterZeroExtension
import HotSpots.Barrel.HeatLift.ProductCylinderGeometry

/-! Exact support and pairing identities for extending the original
outer-zero tests into a larger bounded cylinder. -/
noncomputable section
set_option autoImplicit false
open MeasureTheory Set Metric Filter

namespace HotSpots.Barrel
variable {k p : ℕ} {D : Set (Space k)} {R : Space k → ℝ}

theorem domain_subset_productCylinder {a r : ℝ}
    (hR : ∀ x ∈ D, R x ≤ a) (har : a ≤ r) :
    domain p D R ⊆ ProductCylinder.domain D (ball (0 : Space p) r) := by
  intro z hz
  exact ⟨hz.1, by simpa only [mem_ball,dist_zero_right] using (hz.2.trans_le ((hR _ hz.1).trans har))⟩

theorem closure_subset_productCylinder {a r : ℝ}
    (hc : ContinuousOn R (closure D)) (hp : ∀ x ∈ closure D, 0 < R x)
    (hR : ∀ x ∈ closure D, R x ≤ a) (har : a ≤ r) :
    closure (domain p D R) ⊆ ProductCylinder.domain (closure D) (closedBall (0 : Space p) r) := by
  rw [domain_closure p hc hp]
  intro z hz
  exact ⟨hz.1, by simpa only [mem_closedBall,dist_zero_right] using hz.2.trans ((hR _ hz.1).trans har)⟩

theorem zero_extension_fiber_support {a : ℝ} (hR : ∀ x ∈ D, R x ≤ a)
    (q : Space (k+p) → ℝ) (x : Space k) (w : Space p)
    (hw : w ∉ closedBall (0 : Space p) a) :
    (domain p D R).indicator q (ProductCylinder.point k p (x,w)) = 0 := by
  classical
  apply indicator_of_notMem
  intro hz
  have hh : x ∈ D ∧ ‖w‖ < R x := by
    simpa only [domain,mem_preimage,ProductCylinder.point,ContinuousLinearEquiv.apply_symm_apply,
      openBarrel,mem_setOf_eq] using hz
  exact hw (by simpa only [mem_closedBall,dist_zero_right] using hh.2.le.trans (hR x hh.1))

theorem zero_extension_pairing {K A : Set (Space (k+p))}
    (hK : MeasurableSet K) (hKA : K ⊆ A) (f q : Space (k+p) → ℝ) :
    (∫ z in A, f z * K.indicator q z) = ∫ z in K, f z * q z := by
  classical
  have he : (fun z => f z * K.indicator q z) = K.indicator (fun z => f z * q z) := by
    funext z
    by_cases hz : z ∈ K <;> simp [hz]
  rw [he,integral_indicator hK,Measure.restrict_restrict_of_subset hKA]

theorem zero_extension_gradient_pairing {K A : Set (Space (k+p))}
    (hK : MeasurableSet K) (hKA : K ⊆ A) (G Q : Space (k+p) → Space (k+p)) :
    (∫ z in A, inner ℝ (G z) (K.indicator Q z)) = ∫ z in K, inner ℝ (G z) (Q z) := by
  classical
  have he : (fun z => inner ℝ (G z) (K.indicator Q z)) =
      K.indicator (fun z => inner ℝ (G z) (Q z)) := by
    funext z
    by_cases hz : z ∈ K <;> simp [hz]
  rw [he,integral_indicator hK,Measure.restrict_restrict_of_subset hKA]

end HotSpots.Barrel
