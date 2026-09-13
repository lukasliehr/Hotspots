import HotSpots.Foundations.NormalizedProfileBound

/-! Quantitative data of the actual uniform wing-profile limit. -/
noncomputable section
set_option autoImplicit false
open MeasureTheory Set Filter Metric
open scoped NNReal
namespace HotSpots.Wing
open WeakTransport Cylinder

def clippingError (n : ℕ) (c Q m : ℝ) : ℝ :=
  Q * (8 * c ^ 2 * (2 * Real.sqrt n) ^ 3 / m ^ 2) * Real.exp (12 * c)

structure ClippedCoreProfile {n : ℕ} (m c : ℝ) (Q : ℝ≥0)
    (core : Space (n + 1) → ℝ) (F : Space (n + 1) → ℝ) : Prop where
  continuous : ContinuousOn F (closure (domain n m))
  bounded : ∀ x ∈ closure (domain n m), |F x| ≤ 1
  core_eq : EqOn F core (closure (CorePotential.core n))
  approximation : ∀ z ∈ Icc 0 (length m), ∀ y ∈ closedBall (0 : Space n) (2 * Real.sqrt n),
    |F (point n (4 + z, y)) - core (point n (4, Clipping.vector (Real.exp (-2 * c * characteristicTime m z)) y))| ≤ clippingError n c Q m ∧
    abs (|F (point n (-4 - z, y))| - |core (point n (4, Clipping.vector (Real.exp (-2 * c * characteristicTime m z)) y))|) ≤ clippingError n c Q m

theorem ClippedCoreProfile.of_uniform_profile {n : ℕ} (hn : 0 < n) {m c : ℝ} (hm : 0 < m)
    {Q L : ℝ≥0} {core F : Space (n + 1) → ℝ} {right : ℝ → Space n → ℝ}
    {f : ℝ → Space (n + 1) → ℝ}
    (hF : LipschitzOnWith L F (closure (domain n m))) (hp : HasProfile m core right F)
    (hlim : TendstoUniformlyOn (fun i x => f i x / maxOn (closure (domain n m)) (fun z => |f i z|)) F atTop (closure (domain n m)))
    (hdata : ∀ᶠ i : ℝ in atTop, ContinuousOn (f i) (closure (domain n m)) ∧
      0 < maxOn (closure (domain n m)) (fun x => |f i x|))
    (happrox : ∀ z ∈ Icc 0 (length m), ∀ y ∈ closedBall (0 : Space n) (2 * Real.sqrt n),
      |F (point n (4 + z, y)) - core (point n (4, Clipping.vector (Real.exp (-2 * c * characteristicTime m z)) y))| ≤ clippingError n c Q m ∧
      abs (|F (point n (-4 - z, y))| - |core (point n (4, Clipping.vector (Real.exp (-2 * c * characteristicTime m z)) y))|) ≤ clippingError n c Q m) :
    ClippedCoreProfile m c Q core F :=
  ⟨hF.continuousOn, normalized_limit_abs_le_one (domain_bounded n m).isCompact_closure
    ((domain_nonempty hn hm).mono subset_closure) hdata hlim, hp.core_eq, happrox⟩

end HotSpots.Wing
