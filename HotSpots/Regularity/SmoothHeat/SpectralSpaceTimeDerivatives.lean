import HotSpots.Regularity.SmoothHeat.SpectralSpaceTimeJets

/-! Every time and space coordinate derivative of a finite extended heat
sum is its explicit next jet. -/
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

theorem finiteSpaceTimeJet_time (N k : ℕ) (w : List (Fin d)) (hw : w.length + 1 ≤ K)
    (f : ScalarL2 W) (t : ℝ) (x : Space d) :
    fderiv ℝ (finiteSpaceTimeJet A E N k w (by omega) f) (t, x) timeDirection =
      finiteSpaceTimeJet A E N (k + 1) w (by omega) f (t, x) := by
  let μ := Variational.formValue (scalarMap W) s
  have hg (i : ℕ) := (E.jetEval_contDiff w hw (A.eigen i)).differentiable (by norm_num)
  have ha (i : ℕ) := (heatJetFactor_deriv k (μ i) t).mul_const (inner ℝ f (s.basis i))
  have hd (i : ℕ) : DifferentiableAt ℝ
      (fun p : ℝ × Space d => (heatJetFactor k (μ i) p.1 * inner ℝ f (s.basis i)) *
        E.jetEval w (by omega) p.2 (A.eigen i)) (t, x) :=
    separated_differentiableAt (ha i).differentiableAt (hg i x)
  change fderiv ℝ (fun p => finiteSpaceTimeJet A E N k w (by omega) f p) (t, x) timeDirection = _
  simp_rw [finiteSpaceTimeJet_eq]
  rw [fderiv_fun_sum (fun i _ => hd i)]
  simp only [sum_apply]
  apply Finset.sum_congr rfl
  intro i hi
  exact separated_time_direction (ha i) (hg i x)

theorem finiteSpaceTimeJet_space (N k : ℕ) (w : List (Fin d)) (hw : w.length + 1 ≤ K)
    (f : ScalarL2 W) (t : ℝ) (x : Space d) (j : Fin d) :
    fderiv ℝ (finiteSpaceTimeJet A E N k w (by omega) f) (t, x)
      (spatialDirection (EuclideanSpace.single j 1)) =
      finiteSpaceTimeJet A E N k (w ++ [j]) (by simpa using hw) f (t, x) := by
  let μ := Variational.formValue (scalarMap W) s
  have hg (i : ℕ) := (E.jetEval_contDiff w hw (A.eigen i)).differentiable (by norm_num)
  have ha (i : ℕ) := (heatJetFactor_deriv k (μ i) t).mul_const (inner ℝ f (s.basis i))
  have hd (i : ℕ) : DifferentiableAt ℝ
      (fun p : ℝ × Space d => (heatJetFactor k (μ i) p.1 * inner ℝ f (s.basis i)) *
        E.jetEval w (by omega) p.2 (A.eigen i)) (t, x) :=
    separated_differentiableAt (ha i).differentiableAt (hg i x)
  change fderiv ℝ (fun p => finiteSpaceTimeJet A E N k w (by omega) f p) (t, x) _ = _
  simp_rw [finiteSpaceTimeJet_eq]
  rw [fderiv_fun_sum (fun i _ => hd i)]
  simp only [sum_apply]
  apply Finset.sum_congr rfl
  intro i hi
  rw [separated_space_direction (ha i).differentiableAt (hg i x), E.jetEval_direction w hw j]

end HotSpots.WeightedSobolev
