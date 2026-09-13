import HotSpots.Foundations.DirichletGaussianDomination
import HotSpots.Foundations.GaussianVolumeBound

/-! A uniform one-time bound for the actual Dirichlet heat input one, depending
only on dimension and the equal-volume radius. -/
noncomputable section
set_option autoImplicit false
open MeasureTheory Set Filter Metric
open scoped Topology NNReal
namespace HotSpots.EuclideanHeat

def concentrationTime (d : ℕ) (c R : ℝ) : ℝ := c * R ^ 2 / (2 * d)
def concentrationDelta (d : ℕ) (c : ℝ) : ℝ := Real.exp (-(d : ℝ) * concentrationRate c)

theorem concentrationTime_pos {d : ℕ} (hd : 0 < d) {c R : ℝ} (hc : 1 < c) (hR : 0 < R) :
    0 < concentrationTime d c R := by
  have hd0 : 0 < (d : ℝ) := by exact_mod_cast hd
  have hc0 : 0 < c := lt_trans zero_lt_one hc
  unfold concentrationTime
  positivity

theorem concentrationDelta_bounds {d : ℕ} (hd : 0 < d) {c : ℝ} (hc : 1 < c) :
    0 < concentrationDelta d c ∧ concentrationDelta d c < 1 := by
  refine ⟨Real.exp_pos _, Real.exp_lt_one_iff.mpr ?_⟩
  exact mul_neg_of_neg_of_pos (neg_lt_zero.mpr (by exact_mod_cast hd)) (concentrationRate_pos hc)

theorem domainIntegral_concentration {d : ℕ} {D : Set (Space d)} (hd : 0 < d)
    (ho : IsOpen D) (hb : Bornology.IsBounded D) {c R : ℝ} (hc : 1 < c) (hR : 0 < R)
    (x : Space d) (hv : volume D = volume (ball x R)) :
    domainIntegral D (concentrationTime d c R) x ≤ concentrationDelta d c := by
  have hT := concentrationTime_pos hd hc hR
  have hθ : 0 ≤ (c - 1) / (4 * concentrationTime d c R) :=
    div_nonneg (sub_nonneg.mpr hc.le) (by positivity)
  calc
    _ ≤ ∫ y in ball x R, kernel d (concentrationTime d c R) (x - y) :=
      domainIntegral_le_centered_ball ho hb hT hR x hv
    _ = ∫ y in ball (0 : Space d) R, kernel d (concentrationTime d c R) y :=
      centered_ball_kernel_integral d _ R x
    _ ≤ Real.exp (((c - 1) / (4 * concentrationTime d c R)) * R ^ 2) *
        (1 + 4 * ((c - 1) / (4 * concentrationTime d c R)) * concentrationTime d c R) ^ (-((d : ℝ) / 2)) :=
      ball_kernel_chernoff d hT hR hθ
    _ = _ := chernoff_optimal hd hc hR

end HotSpots.EuclideanHeat

namespace HotSpots.Dirichlet
open EuclideanHeat

theorem gaussian_concentration {d : ℕ} {D : Set (Space d)} (hd : 0 < d)
    (hD : IsBoundedConvexDomain D) {c : ℝ} (hc : 1 < c)
    [IsFiniteMeasure (volume.restrict D)] :
    ∀ᵐ x ∂(OrdinaryNeumann.weight D).measure,
      heat (OrdinaryNeumann.weight D) hd hD.2.1 hD.2.2.1 hD.2.2.2 hD.1
        (concentrationTime d c (VolumeInertia.equalVolumeRadius D)).toNNReal
        (FiniteMean.oneL2 (OrdinaryNeumann.weight D).measure) x ≤ concentrationDelta d c := by
  have hR := VolumeInertia.equalVolumeRadius_pos hd hD.2.1 hD.2.2.1 hD.1
  have hG := gaussian_domination hd hD (concentrationTime_pos hd hc hR)
  apply (OrdinaryNeumann.weight D).ae_iff.mpr
  filter_upwards [hG] with x hx
  exact hx.2.trans (domainIntegral_concentration hd hD.2.1 hD.2.2.1 hc hR x
    (VolumeInertia.equalVolumeRadius_volume hd hD.2.1 hD.2.2.1 hD.1 x))

end HotSpots.Dirichlet
