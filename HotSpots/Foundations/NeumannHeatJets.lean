import HotSpots.Foundations.SpectralL2HeatJets
import HotSpots.Foundations.FormHeat
import HotSpots.Foundations.NeumannHeatGradient

/-! Every positive-time spectral derivative is in the actual form domain
and satisfies its full-test weak equation. -/
noncomputable section
set_option autoImplicit false
open Filter Set
open scoped Topology NNReal

namespace HotSpots.Variational
open Spectral
variable {V H : Type*}
  [NormedAddCommGroup V] [InnerProductSpace ℝ V] [CompleteSpace V]
  [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]
  (J : V →L[ℝ] H) (s : CompactSpectrum.OrderedData (resolvent J)) (hJ : ‖J‖ ≤ 1)

def heatJetLift (k : ℕ) (t : ℝ) (f : H) : V :=
  lift J (l2HeatJet s.basis (formValue J s) k t f -
    l2HeatJet s.basis (formValue J s) (k + 1) t f)

include hJ in
theorem heatJetLift_scalar (k : ℕ) {t : ℝ} (ht : 0 < t) (f : H) :
    J (heatJetLift J s k t f) = l2HeatJet s.basis (formValue J s) k t f := by
  apply basis_ext s.basis
  intro i
  change inner ℝ (resolvent J
    (l2HeatJet s.basis (formValue J s) k t f -
      l2HeatJet s.basis (formValue J s) (k + 1) t f)) (s.basis i) = _
  have he := (resolvent_symmetric J)
    (l2HeatJet s.basis (formValue J s) k t f -
      l2HeatJet s.basis (formValue J s) (k + 1) t f) (s.basis i)
  change inner ℝ (resolvent J _) (s.basis i) = inner ℝ _ (resolvent J (s.basis i)) at he
  rw [he, s.eigen, real_inner_smul_right, inner_sub_left,
    l2HeatJet_inner s.basis (formValue J s) (formValue_nonneg J s hJ) k ht,
    l2HeatJet_inner s.basis (formValue J s) (formValue_nonneg J s hJ) (k + 1) ht]
  have hf : heatJetFactor (k + 1) (formValue J s i) t =
      -(formValue J s i) * heatJetFactor k (formValue J s i) t := by
    unfold heatJetFactor
    rw [pow_succ]
    ring
  rw [hf]
  have hcoef : s.value i * (1 + formValue J s i) = 1 := by
    rw [one_add_formValue, mul_inv_cancel₀ (s.positive i).ne']
  calc
    _ = (s.value i * (1 + formValue J s i)) *
      (heatJetFactor k (formValue J s i) t * inner ℝ f (s.basis i)) := by ring
    _ = _ := by rw [hcoef, one_mul]

include hJ in
theorem heatJetLift_weak (k : ℕ) {t : ℝ} (ht : 0 < t) (f : H) (v : V) :
    energy J (heatJetLift J s k t f) v =
      -inner ℝ (l2HeatJet s.basis (formValue J s) (k + 1) t f) (J v) := by
  unfold energy
  rw [heatJetLift_scalar J s hJ k ht]
  change inner ℝ (lift J
    (l2HeatJet s.basis (formValue J s) k t f -
      l2HeatJet s.basis (formValue J s) (k + 1) t f)) v - _ = _
  rw [lift_variational, inner_sub_left]
  ring

include hJ in
theorem heatJetLift_deriv (k : ℕ) {t : ℝ} (ht : 0 < t) (f : H) :
    HasDerivAt (fun r => heatJetLift J s k r f) (heatJetLift J s (k + 1) t f) t := by
  exact (lift J).hasFDerivAt.comp_hasDerivAt t
    ((l2HeatJet_deriv s.basis (formValue J s) (formValue_nonneg J s hJ) k ht f).sub
      (l2HeatJet_deriv s.basis (formValue J s) (formValue_nonneg J s hJ) (k + 1) ht f))

include hJ in
theorem heatJetLift_norm_le (k : ℕ) {a t : ℝ} (ha : 0 < a) (hat : a ≤ t) (f : H) :
    ‖heatJetLift J s k t f‖ ≤ (polynomialBound k a + polynomialBound (k + 1) a) * ‖f‖ := by
  have hL : ‖lift J‖ ≤ 1 := by simpa only [lift, LinearIsometryEquiv.norm_map] using hJ
  calc
    _ ≤ ‖lift J‖ * ‖l2HeatJet s.basis (formValue J s) k t f -
        l2HeatJet s.basis (formValue J s) (k + 1) t f‖ := (lift J).le_opNorm _
    _ ≤ ‖l2HeatJet s.basis (formValue J s) k t f -
        l2HeatJet s.basis (formValue J s) (k + 1) t f‖ := mul_le_of_le_one_left (norm_nonneg _) hL
    _ ≤ ‖l2HeatJet s.basis (formValue J s) k t f‖ +
        ‖l2HeatJet s.basis (formValue J s) (k + 1) t f‖ := norm_sub_le _ _
    _ ≤ _ := by
      rw [add_mul]
      exact add_le_add
        (l2HeatJet_norm_le s.basis (formValue J s) (formValue_nonneg J s hJ) k ha hat f)
        (l2HeatJet_norm_le s.basis (formValue J s) (formValue_nonneg J s hJ) (k + 1) ha hat f)

theorem heatJetLift_zero (hi : Function.Injective J) (t : ℝ≥0) (ht : 0 < t) (f : H) :
    heatJetLift J s 0 t f = heatLift J s hJ hi t ht f := by
  apply hi
  exact (heatJetLift_scalar J s hJ 0 (show 0 < (t : ℝ) from ht) f).trans
    ((l2HeatJet_zero s.basis (formValue J s) (formValue_nonneg J s hJ)
      (show 0 < (t : ℝ) from ht) f).trans (heatLift_scalar J s hJ hi t ht f).symm)

end HotSpots.Variational

namespace HotSpots.WeightedSobolev
open Spectral
variable {d : ℕ} {D : Set (Space d)} (W : Weight D) (hd : 0 < d)
  (ho : IsOpen D) (hb : Bornology.IsBounded D) (hc : Convex ℝ D) (hn : D.Nonempty)

def neumannHeatJet (k : ℕ) (t : ℝ) (f : ScalarL2 W) : ScalarL2 W :=
  l2HeatJet (convexSpectrum W hd ho hb hc hn).basis
    (Variational.formValue (scalarMap W) (convexSpectrum W hd ho hb hc hn)) k t f

def neumannHeatJetLift (k : ℕ) (t : ℝ) (f : ScalarL2 W) : graph W :=
  Variational.heatJetLift (scalarMap W) (convexSpectrum W hd ho hb hc hn) k t f

theorem neumannHeatJetLift_scalar (k : ℕ) {t : ℝ} (ht : 0 < t) (f : ScalarL2 W) :
    scalarMap W (neumannHeatJetLift W hd ho hb hc hn k t f) = neumannHeatJet W hd ho hb hc hn k t f :=
  Variational.heatJetLift_scalar _ _ (scalarMap_norm_le_one W) k ht f

theorem neumannHeatJetLift_weak (k : ℕ) {t : ℝ} (ht : 0 < t) (f : ScalarL2 W) (v : graph W) :
    energy W (neumannHeatJetLift W hd ho hb hc hn k t f) v =
      -inner ℝ (neumannHeatJet W hd ho hb hc hn (k + 1) t f) (scalarMap W v) := by
  rw [← variational_energy]
  exact Variational.heatJetLift_weak _ _ (scalarMap_norm_le_one W) k ht f v

theorem neumannHeatJet_deriv (k : ℕ) {t : ℝ} (ht : 0 < t) (f : ScalarL2 W) :
    HasDerivAt (fun r => neumannHeatJet W hd ho hb hc hn k r f)
      (neumannHeatJet W hd ho hb hc hn (k + 1) t f) t :=
  l2HeatJet_deriv _ _ (Variational.formValue_nonneg _ _ (scalarMap_norm_le_one W)) k ht f

theorem neumannHeatJet_zero (t : ℝ≥0) (ht : 0 < t) (f : ScalarL2 W) :
    neumannHeatJet W hd ho hb hc hn 0 t f = neumannHeat W hd ho hb hc hn t f :=
  l2HeatJet_zero _ _ (Variational.formValue_nonneg _ _ (scalarMap_norm_le_one W)) ht f


theorem neumannHeatJet_semigroup (k : ℕ) (a : ℝ≥0) {t : ℝ} (ht : 0 < t) (f : ScalarL2 W) :
    neumannHeat W hd ho hb hc hn a (neumannHeatJet W hd ho hb hc hn k t f) =
      neumannHeatJet W hd ho hb hc hn k ((a : ℝ) + t) f :=
  l2HeatJet_semigroup _ _ (Variational.formValue_nonneg _ _ (scalarMap_norm_le_one W)) k a ht f

theorem neumannHeatJet_norm_le (k : ℕ) {a t : ℝ} (ha : 0 < a) (hat : a ≤ t) (f : ScalarL2 W) :
    ‖neumannHeatJet W hd ho hb hc hn k t f‖ ≤ polynomialBound k a * ‖f‖ :=
  l2HeatJet_norm_le _ _ (Variational.formValue_nonneg _ _ (scalarMap_norm_le_one W)) k ha hat f

end HotSpots.WeightedSobolev
