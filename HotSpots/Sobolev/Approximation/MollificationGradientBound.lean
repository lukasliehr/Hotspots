import HotSpots.Sobolev.Approximation.DomainMollification
import HotSpots.Sobolev.Approximation.ConvexSmoothDensity

/-! Nonnegative convolution preserves the actual essential gradient bound. -/

noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 800000
open MeasureTheory Set Metric Filter
open scoped Topology ContDiff Convolution

namespace HotSpots.Mollification

variable {d : ℕ} {O : Set (Space d)}

theorem indicator_gradient_bound (hO : MeasurableSet O) {G : Space d → Space d}
    {L : ℝ} (hL : 0 ≤ L) (hG : ∀ᵐ x ∂volume.restrict O, ‖G x‖ ≤ L) :
    ∀ᵐ x ∂volume, ‖O.indicator G x‖ ≤ L := by
  have h := (ae_restrict_iff' hO).mp hG
  filter_upwards [h] with x hx
  by_cases hxO : x ∈ O
  · simpa only [indicator_of_mem hxO] using hx hxO
  · simpa only [indicator_of_notMem hxO, norm_zero] using hL

theorem norm_mollify_gradient_le (k : ProbabilityKernel d)
    (hO : MeasurableSet O) {f : Space d → ℝ} {G : Space d → Space d}
    (hf : HasH1Gradient O f G) (hk : ContDiff ℝ ∞ k) (hc : HasCompactSupport k)
    {L : ℝ} (hL : 0 ≤ L) (hG : ∀ᵐ x ∂volume.restrict O, ‖G x‖ ≤ L)
    (x : Space d) (hs : tsupport (fun y => k (x - y)) ⊆ O) :
    ‖gradient (mollify O k f) x‖ ≤ L := by
  rw [mollify_gradient_eq_convolution hO hf hk hc x hs,
    ← k.average_eq_convolution, L2Translation.average]
  have ht : ∀ᵐ h ∂volume, ‖O.indicator G (x - h)‖ ≤ L :=
    (volume.measurePreserving_sub_left x).quasiMeasurePreserving.ae
      (indicator_gradient_bound hO hL hG)
  have ha : k.measure ≪ volume := withDensity_absolutelyContinuous _ _
  simpa using norm_integral_le_of_norm_le_const (μ := k.measure) (ha.ae_le ht)

theorem eventually_mollify_gradient_bound (hO : MeasurableSet O)
    {S : Set (Space d)} {b : ℝ} (hb : 0 < b)
    (hbuffer : ∀ x ∈ S, closedBall x b ⊆ O)
    {f : Space d → ℝ} {G : Space d → Space d} (hf : HasH1Gradient O f G)
    {L : ℝ} (hL : 0 ≤ L) (hG : ∀ᵐ x ∂volume.restrict O, ‖G x‖ ≤ L) :
    ∀ᶠ n : ℕ in atTop, ∀ x ∈ S,
      ‖gradient (mollify O (ProbabilityKernel.ofBump (bump d n)) f) x‖ ≤ L := by
  filter_upwards [(bump_rOut_tendsto d).eventually (gt_mem_nhds hb)] with n hn x hx
  have hs : tsupport (ProbabilityKernel.ofBump (bump d n)) ⊆
      closedBall (0 : Space d) (bump d n).rOut := by rw [ProbabilityKernel.ofBump_tsupport]
  have htest := (translated_kernel_support hs x).trans
    ((closedBall_subset_closedBall hn.le).trans (hbuffer x hx))
  exact norm_mollify_gradient_le (ProbabilityKernel.ofBump (bump d n)) hO hf
    (bump d n).contDiff_normed (bump d n).hasCompactSupport_normed hL hG x htest

end HotSpots.Mollification

namespace HotSpots.ConvexDomain

variable {d : ℕ} {K : Set (Space d)}

theorem affine_gradient_bound (a : Space d) {t L : ℝ} (ht : 0 < t)
    {G : Space d → Space d} (hG : ∀ᵐ x ∂volume.restrict K, ‖G x‖ ≤ L) :
    ∀ᵐ x ∂volume.restrict (homothety a t ⁻¹' K),
      ‖t • G (homothety a t x)‖ ≤ t * L := by
  filter_upwards [(homothety_quasiMeasurePreserving a ht.ne' K).ae hG] with x hx
  rw [norm_smul, Real.norm_eq_abs, abs_of_pos ht]
  exact mul_le_mul_of_nonneg_left hx ht.le

end HotSpots.ConvexDomain
