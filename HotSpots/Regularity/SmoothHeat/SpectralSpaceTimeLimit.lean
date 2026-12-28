import HotSpots.Regularity.SmoothHeat.SpectralSpaceTimeDerivatives

/-! Uniform convergence of the explicit finite jets identifies the actual
joint Fréchet derivative on the positive time cylinder. -/
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 800000
open MeasureTheory Set Filter
open scoped Topology ContDiff

namespace HotSpots.WeightedSobolev
open Spectral ClassicalPDE
variable {d r K : ℕ} {D : Set (Space d)} {W : Weight D}
  {s : CompactSpectrum.OrderedData (Variational.resolvent (scalarMap W))}
  (A : SpectralArrayData W s r) (E : WeakArray.CkExtensionData D D K (2 * r))

def nextSpaceTimeJet (k : ℕ) (w : List (Fin d)) (hw : w.length + 1 ≤ K)
    (f : ScalarL2 W) : Option (Fin d) → ℝ × Space d → ℝ
  | none => spaceTimeJet A E (k + 1) w (by omega) f
  | some i => spaceTimeJet A E k (w ++ [i]) (by simpa using hw) f

theorem spaceTimeJet_continuousAt (k : ℕ) (w : List (Fin d)) (hw : w.length ≤ K)
    (f : ScalarL2 W) {p : ℝ × Space d} (hp : 0 < p.1) :
    ContinuousAt (spaceTimeJet A E k w hw f) p := by
  let a := p.1 / 2
  have ha : 0 < a := half_pos hp
  have hS : IsOpen {z : ℝ × Space d | a < z.1} := isOpen_lt continuous_const continuous_fst
  have huni := (spaceTimeJet_uniform A E k w hw ha f).mono
    (show {z : ℝ × Space d | a < z.1} ⊆ {z | a ≤ z.1} from by intro z hz; exact (show a < z.1 from hz).le)
  have hc := huni.continuousOn (Eventually.of_forall (fun N =>
    (finiteSpaceTimeJet_contDiff A E N k 0 w (by simpa using hw) f).continuous.continuousOn)).frequently
  exact (hc p (half_lt_self hp)).continuousAt (hS.mem_nhds (half_lt_self hp))

theorem spaceTimeJet_hasFDerivAt (k : ℕ) (w : List (Fin d)) (hw : w.length + 1 ≤ K)
    (f : ScalarL2 W) {p : ℝ × Space d} (hp : 0 < p.1) :
    HasFDerivAt (spaceTimeJet A E k w (by omega) f)
      (jetAssemble d (fun i => nextSpaceTimeJet A E k w hw f i p)) p := by
  let a := p.1 / 2
  have ha : 0 < a := half_pos hp
  let S : Set (ℝ × Space d) := {z | a < z.1}
  have hS : IsOpen S := isOpen_lt continuous_const continuous_fst
  have hsub : S ⊆ {z : ℝ × Space d | a ≤ z.1} := by intro z hz; exact (show a < z.1 from hz).le
  apply hasFDerivAt_limit_jets hS
    (fun N => ((finiteSpaceTimeJet_contDiff A E N k 1 w hw f).differentiable (by norm_num)).differentiableOn)
    (fun z hz => ((spaceTimeJet_uniform A E k w (by omega) ha f).mono hsub).tendsto_at hz)
    _ (half_lt_self hp)
  intro i
  cases i with
  | none =>
    have he (N : ℕ) :
        (fun z => fderiv ℝ (finiteSpaceTimeJet A E N k w (by omega) f) z (jetDirection none)) =
          finiteSpaceTimeJet A E N (k + 1) w (by omega) f := by
      funext z
      exact finiteSpaceTimeJet_time A E N k w hw f z.1 z.2
    rw [funext he]
    exact (spaceTimeJet_uniform A E (k + 1) w (by omega) ha f).mono hsub
  | some i =>
    have he (N : ℕ) :
        (fun z => fderiv ℝ (finiteSpaceTimeJet A E N k w (by omega) f) z (jetDirection (some i))) =
          finiteSpaceTimeJet A E N k (w ++ [i]) (by simpa using hw) f := by
      funext z
      exact finiteSpaceTimeJet_space A E N k w hw f z.1 z.2 i
    rw [funext he]
    exact (spaceTimeJet_uniform A E k (w ++ [i]) (by simpa using hw) ha f).mono hsub

end HotSpots.WeightedSobolev
