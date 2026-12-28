import HotSpots.Wings.Transport.ActualWingSubsequenceProfile
import HotSpots.Wings.Transport.CompactProfileLimit

/-! Full uniform convergence follows from the proved classification of all
subsequential limits of the actual normalized eigenfunctions. -/

noncomputable section
set_option autoImplicit false
open MeasureTheory Set Filter Metric
open scoped Topology NNReal BoundedContinuousFunction

namespace HotSpots.Wing
open WeightedSobolev Cylinder WeakTransport

theorem normalized_family_uniform_profile
    {n : ℕ} {c m : ℝ} (hc : 0 ≤ c) (hm : 0 < m)
    (hM : ∀ y : Space n, ‖y‖ ≤ 3 * Real.sqrt n → 4 * excessSum c y ≤ m ^ 2)
    (hn : 0 < n) {E : Space (n + 1) → ℝ} {K : ℝ≥0} (hE : LipschitzWith K E)
    (he : ∀ z, E (reflection n z) = E z)
    {B : ℝ≥0}
    (hb : LipschitzOnWith B
      (fun y : Space n => (radial c m y)⁻¹ • gradient (excessSum c) y)
      (closedBall 0 (2 * Real.sqrt n)))
    (hrad : ∀ y ∈ closedBall (0 : Space n) (2 * Real.sqrt n),
      0 ≤ inner ℝ y ((radial c m y)⁻¹ • gradient (excessSum c) y))
    {lambda M : ℝ → ℝ} {lambda0 : ℝ}
    (hLambda : Tendsto lambda atTop (𝓝 lambda0))
    (F : ∀ ell : ℝ, graph (weight hc hm hM hn hE ell))
    {f : ℝ → Space (n + 1) → ℝ} {core : Space (n + 1) → ℝ} {L : ℝ≥0}
    (hcorelim : TendstoUniformlyOn (fun ell q => f ell q / M ell) core atTop
      (closure (CorePotential.core n)))
    (hodd : ∀ᶠ ell : ℝ in atTop, ∀ x ∈ closure (domain n m),
      f ell (reflection n x) = -f ell x)
    (hgood : ∀ᶠ ell : ℝ in atTop,
      IsFormEigenfunction (weight hc hm hM hn hE ell) (lambda ell) (F ell) ∧
      scalarMap (weight hc hm hM hn hE ell) (F ell)
        =ᵐ[(weight hc hm hM hn hE ell).measure] f ell ∧
      HasH1Gradient (domain n m) (fun q => f ell q / M ell)
        (fun q => (M ell)⁻¹ • gradientMap (weight hc hm hM hn hE ell) (F ell) q) ∧
      LipschitzOnWith L (fun q => f ell q / M ell) (closure (domain n m)))
    {g : ℝ → ((closure (domain n m) : Set (Space (n + 1))) →ᵇ ℝ)}
    {S : Set ((closure (domain n m) : Set (Space (n + 1))) →ᵇ ℝ)}
    (hS : IsCompact S) (hg : ∀ᶠ ell : ℝ in atTop, g ell ∈ S)
    (hgeq : ∀ᶠ ell : ℝ in atTop, ∀ x, g ell x = f ell x / M ell) :
    ∃ phi : Space (n + 1) → ℝ,
      LipschitzOnWith L phi (closure (domain n m)) ∧
      HasProfile m core
        (fun z y => core (point n (4,
          (characteristicFlow (R := ⟨2 * Real.sqrt n, by positivity⟩) hb m (length m)).toFun
            (characteristicTime m z) y))) phi ∧
      TendstoUniformlyOn (fun ell q => f ell q / M ell) phi atTop (closure (domain n m)) := by
  let P := fun phi : Space (n + 1) → ℝ =>
    LipschitzOnWith L phi (closure (domain n m)) ∧
      HasProfile m core
        (fun z y => core (point n (4,
          (characteristicFlow (R := ⟨2 * Real.sqrt n, by positivity⟩) hb m (length m)).toFun
            (characteristicTime m z) y))) phi
  obtain ⟨phi, hphi, hlim⟩ :=
    CompactLipschitzFamily.exists_uniform_limit_of_unique_profile
      (f := fun ell q => f ell q / M ell) hS hg hgeq P (by
      intro ell hEll phi hlim
      have hcore : TendstoUniformlyOn (fun j q => f (ell j) q / M (ell j)) core atTop
          (closure (CorePotential.core n)) := by
        apply Metric.tendstoUniformlyOn_iff.mpr
        intro ε hε
        exact hEll.eventually (Metric.tendstoUniformlyOn_iff.mp hcorelim ε hε)
      exact normalized_subsequence_profile hc hm hM hn hE he hb hrad hEll
        (hLambda.comp hEll) (fun j => F (ell j)) hlim hcore
        (hEll.eventually hodd) (hEll.eventually hgood)) (by
      intro phi psi hphi hpsi
      exact hphi.2.unique hn hpsi.2)
  exact ⟨phi, hphi.1, hphi.2, hlim⟩

end HotSpots.Wing
