import HotSpots.UpperBound.EuclideanHeatKernelCalculus
import HotSpots.UpperBound.CompactSupportedSmoothIntegral
import HotSpots.Spectrum.Dirichlet.PlaneWaveGreen

/-! The actual convolution of the Euclidean heat kernel with the domain
indicator. It is bounded between zero and one and smooth in positive time
and all ambient spatial points, including the frontier. -/
noncomputable section
set_option autoImplicit false
open MeasureTheory Set Filter Laplacian
open scoped Topology ContDiff
namespace HotSpots.EuclideanHeat

def domainIntegral {d : ℕ} (D : Set (Space d)) (t : ℝ) (x : Space d) : ℝ :=
  ∫ y in D, kernel d t (x - y)

theorem translated_kernel_integrable (d : ℕ) {t : ℝ} (ht : 0 < t) (x : Space d) :
    Integrable (fun y => kernel d t (x - y)) volume :=
  (kernel_integrable d ht).comp_sub_left x

theorem translated_kernel_mass (d : ℕ) {t : ℝ} (ht : 0 < t) (x : Space d) :
    (∫ y, kernel d t (x - y)) = 1 := by
  rw [integral_sub_left_eq_self (kernel d t) volume x, kernel_mass d ht]

theorem domainIntegral_nonneg {d : ℕ} (D : Set (Space d)) {t : ℝ}
    (ht : 0 < t) (x : Space d) : 0 ≤ domainIntegral D t x :=
  integral_nonneg fun y => (kernel_pos d ht (x - y)).le

theorem domainIntegral_le_one {d : ℕ} (D : Set (Space d)) {t : ℝ}
    (ht : 0 < t) (x : Space d) : domainIntegral D t x ≤ 1 := by
  calc
    _ ≤ ∫ y, kernel d t (x - y) := setIntegral_le_integral
      (translated_kernel_integrable d ht x) (Eventually.of_forall fun y => (kernel_pos d ht _).le)
    _ = 1 := translated_kernel_mass d ht x

def logDomainIntegral {d : ℕ} (D : Set (Space d)) (q : ℝ × Space d) : ℝ :=
  ∫ y in D, logKernel d (q.1, q.2 - y)

theorem logDomainIntegral_eq {d : ℕ} (D : Set (Space d)) (s : ℝ) (x : Space d) :
    logDomainIntegral D (s, x) = domainIntegral D (Real.exp s) x := by
  simp only [logDomainIntegral, logKernel_eq, domainIntegral]

theorem logDomainIntegral_contDiff {d : ℕ} {D : Set (Space d)}
    (ho : IsOpen D) (hb : Bornology.IsBounded D) : ContDiff ℝ ∞ (logDomainIntegral D) := by
  letI : IsFiniteMeasure (volume.restrict D) := ⟨by simpa using hb.measure_lt_top (μ := volume)⟩
  change ContDiff ℝ ∞ (fun q : ℝ × Space d => ∫ y in D, logKernel d (q.1, q.2 - y))
  apply CompactSupported.contDiff_integral (μ := volume.restrict D)
    (F := fun q : (ℝ × Space d) × Space d => logKernel d (q.1.1, q.1.2 - q.2)) hb.isCompact_closure
    ((ae_restrict_mem ho.measurableSet).mono fun y hy => subset_closure hy)
  exact (logKernel_contDiff d).comp
    ((contDiff_fst.fst).prodMk (contDiff_fst.snd.sub contDiff_snd))

theorem domainIntegral_contDiff {d : ℕ} {D : Set (Space d)}
    (ho : IsOpen D) (hb : Bornology.IsBounded D) {t : ℝ} (ht : 0 < t) :
    ContDiff ℝ ∞ (domainIntegral D t) := by
  have he : domainIntegral D t = fun x => logDomainIntegral D (Real.log t, x) := by
    funext x
    rw [logDomainIntegral_eq, Real.exp_log ht]
  rw [he]
  exact (logDomainIntegral_contDiff ho hb).comp (contDiff_const.prodMk contDiff_id)

theorem domainIntegral_joint_contDiffAt {d : ℕ} {D : Set (Space d)}
    (ho : IsOpen D) (hb : Bornology.IsBounded D) {q : ℝ × Space d} (ht : 0 < q.1) :
    ContDiffAt ℝ ∞ (fun p : ℝ × Space d => domainIntegral D p.1 p.2) q := by
  have hh : ContDiffAt ℝ ∞ (fun p : ℝ × Space d =>
      logDomainIntegral D (Real.log p.1, p.2)) q :=
    (logDomainIntegral_contDiff ho hb).contDiffAt.comp q
      ((contDiffAt_fst.log ht.ne').prodMk contDiffAt_snd)
  apply hh.congr_of_eventuallyEq
  filter_upwards [continuous_fst.continuousAt.eventually (eventually_gt_nhds ht)] with p hp
  rw [logDomainIntegral_eq, Real.exp_log hp]

def domainPair {d : ℕ} {D : Set (Space d)} (ho : IsOpen D) (hb : Bornology.IsBounded D)
    (t : ℝ) (ht : 0 < t) : WeightedSobolev.graph (OrdinaryNeumann.weight D) :=
  Dirichlet.smoothPair ho hb (domainIntegral D t) ((domainIntegral_contDiff ho hb ht).of_le (by simp))

theorem domainPair_scalar {d : ℕ} {D : Set (Space d)} (ho : IsOpen D) (hb : Bornology.IsBounded D)
    (t : ℝ) (ht : 0 < t) :
    WeightedSobolev.scalarMap (OrdinaryNeumann.weight D) (domainPair ho hb t ht) =ᵐ[
      (OrdinaryNeumann.weight D).measure] domainIntegral D t :=
  Dirichlet.smoothPair_scalar ho hb _ _

end HotSpots.EuclideanHeat
