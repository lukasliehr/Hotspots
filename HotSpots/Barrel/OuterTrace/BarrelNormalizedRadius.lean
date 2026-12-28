import HotSpots.Barrel.OuterTrace.LipschitzPositiveReciprocal
import HotSpots.Barrel.Angular.BarrelCoordinateHilbert
import HotSpots.Sobolev.Approximation.LipschitzWeakGradient

/-! The actual normalized radial coordinate is Lipschitz on the barrel.
Its weak gradient is constructed by the proved Lipschitz weak-gradient theorem. -/
noncomputable section
set_option autoImplicit false
open MeasureTheory Set Metric
open scoped NNReal

namespace HotSpots.Barrel
variable {k p : ℕ} {D : Set (Space k)} {R : Space k → ℝ}

def normalizedRadius (R : Space k → ℝ) (z : Space (k + p)) : ℝ :=
  ‖fiberMap k p z‖ / R (baseMap k p z)

def normalizedRadiusConstant (k p : ℕ) (L m C : ℝ≥0) : ℝ≥0 :=
  m⁻¹ * ‖fiberMap k p‖₊ + C * ((L / m ^ 2) * ‖baseMap k p‖₊)

theorem normalizedRadius_lipschitz {L m C : ℝ≥0} (hm : 0 < m)
    (hR : LipschitzOnWith L R (closure D))
    (hlower : ∀ x ∈ closure D, (m : ℝ) ≤ R x)
    (hupper : ∀ x ∈ closure D, R x ≤ (C : ℝ)) :
    LipschitzOnWith (normalizedRadiusConstant k p L m C)
      (normalizedRadius (p := p) R) (domain p D R) := by
  have hmr : 0 < (m : ℝ) := by exact_mod_cast hm
  have hinv := lipschitzOn_inv_of_positive_lower hm hR hlower
  have hmap : MapsTo (baseMap k p) (domain p D R) (closure D) :=
    fun z hz => subset_closure hz.1
  have hi : LipschitzOnWith ((L / m ^ 2) * ‖baseMap k p‖₊)
      (fun z => (R (baseMap k p z))⁻¹) (domain p D R) := by
    simpa only [Function.comp_def] using
      hinv.comp (baseMap k p).lipschitz.lipschitzOnWith hmap
  have hn : LipschitzOnWith ‖fiberMap k p‖₊
      (fun z => ‖fiberMap k p z‖) (domain p D R) := by
    apply LipschitzOnWith.of_dist_le_mul
    intro z hz w hw
    exact (dist_norm_norm_le _ _).trans ((fiberMap k p).lipschitz.dist_le_mul z w)
  have hib : ∀ z ∈ domain p D R, ‖(R (baseMap k p z))⁻¹‖ ≤ ((m⁻¹ : ℝ≥0) : ℝ) := by
    intro z hz
    have hr := hlower (baseMap k p z) (subset_closure hz.1)
    have hrpos : 0 < R (baseMap k p z) := hmr.trans_le hr
    rw [norm_inv, Real.norm_of_nonneg hrpos.le, NNReal.coe_inv]
    simpa only [one_div] using one_div_le_one_div_of_le hmr hr
  have hnb : ∀ z ∈ domain p D R, ‖‖fiberMap k p z‖‖ ≤ (C : ℝ) := by
    intro z hz
    rw [norm_norm]
    exact hz.2.le.trans (hupper _ (subset_closure hz.1))
  have hprod := lipschitzOn_smul_of_bounded hi hn hib hnb
  change LipschitzOnWith (normalizedRadiusConstant k p L m C)
    (fun z => ‖fiberMap k p z‖ / R (baseMap k p z)) (domain p D R)
  simpa only [normalizedRadiusConstant, smul_eq_mul,
    div_eq_mul_inv, mul_comm] using! hprod

theorem normalizedRadius_mem_Ico {m : ℝ≥0} (hm : 0 < m)
    (hlower : ∀ x ∈ D, (m : ℝ) ≤ R x)
    {z : Space (k + p)} (hz : z ∈ domain p D R) :
    normalizedRadius (p := p) R z ∈ Ico (0 : ℝ) 1 := by
  have hmr : 0 < (m : ℝ) := by exact_mod_cast hm
  have hr : 0 < R (baseMap k p z) := hmr.trans_le (hlower _ hz.1)
  exact ⟨div_nonneg (norm_nonneg _) hr.le, (div_lt_one hr).mpr hz.2⟩

theorem normalizedRadius_hasH1Gradient (ho : IsOpen D) (hb : Bornology.IsBounded D)
    {L m C : ℝ≥0} (hm : 0 < m) (hR : LipschitzOnWith L R (closure D))
    (hlower : ∀ x ∈ closure D, (m : ℝ) ≤ R x)
    (hupper : ∀ x ∈ closure D, R x ≤ (C : ℝ)) :
    HasH1Gradient (domain p D R) (normalizedRadius (p := p) R)
      (gradient (normalizedRadius (p := p) R)) :=
  LipschitzAnalysis.hasH1Gradient_of_lipschitzOn_bounded
    (domain_open p ho hR.continuousOn) (domain_bounded p hb hR.continuousOn)
    (normalizedRadius_lipschitz hm hR hlower hupper)

theorem normalizedRadius_gradient_bound (ho : IsOpen D)
    {L m C : ℝ≥0} (hm : 0 < m) (hR : LipschitzOnWith L R (closure D))
    (hlower : ∀ x ∈ closure D, (m : ℝ) ≤ R x)
    (hupper : ∀ x ∈ closure D, R x ≤ (C : ℝ))
    {z : Space (k + p)} (hz : z ∈ domain p D R) :
    ‖gradient (normalizedRadius (p := p) R) z‖ ≤
      (normalizedRadiusConstant k p L m C : ℝ) :=
  LipschitzAnalysis.norm_gradient_le_on (domain_open p ho hR.continuousOn)
    (normalizedRadius_lipschitz hm hR hlower hupper) hz

end HotSpots.Barrel
