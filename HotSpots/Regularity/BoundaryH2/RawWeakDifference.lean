import HotSpots.Sobolev.Cylinder.WeakTranslation
import HotSpots.Regularity.DifferenceQuotients.WeakSupportLocality

/-! Literal vector-valued difference quotients, including their actual weak
gradient and compact scalar support. These are the boundary energy tests. -/
noncomputable section
set_option autoImplicit false
open MeasureTheory Set Filter

namespace HotSpots.WeakDifference
variable {d : ℕ} {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

def raw (v : Space d) (h : ℝ) (f : Space d → E) (x : Space d) : E :=
  h⁻¹ • (f (x + h • v) - f x)

theorem raw_add (v : Space d) (h : ℝ) (f g : Space d → E) (x : Space d) :
    raw v h (f + g) x = raw v h f x + raw v h g x := by
  simp only [raw, Pi.add_apply, smul_add]
  module

theorem raw_smul (v : Space d) (h c : ℝ) (f : Space d → E) (x : Space d) :
    raw v h (c • f) x = c • raw v h f x := by
  simp only [raw, Pi.smul_apply, ← smul_sub]
  exact smul_comm _ _ _

theorem raw_real (v : Space d) (h : ℝ) (f : Space d → ℝ) (x : Space d) :
    raw v h f x = (f (x + h • v) - f x) / h := by
  simp only [raw, smul_eq_mul, div_eq_mul_inv, mul_comm]

theorem raw_mul (v : Space d) (h : ℝ) (a f : Space d → ℝ) (x : Space d) :
    raw v h (a * f) x = a (x + h • v) * raw v h f x + raw v h a x * f x := by
  simp only [raw, Pi.mul_apply, smul_eq_mul]
  ring

theorem raw_clm {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    (v : Space d) (h : ℝ) (A : Space d → E →L[ℝ] F) (g : Space d → E) (x : Space d) :
    raw v h (fun y => A y (g y)) x = A (x + h • v) (raw v h g x) + raw v h A x (g x) := by
  simp only [raw, map_smul, map_sub, ContinuousLinearMap.smul_apply, ContinuousLinearMap.sub_apply]
  module

theorem compact_support (v : Space d) (h : ℝ) {f : Space d → E}
    (hf : HasCompactSupport f) : HasCompactSupport (raw v h f) :=
  ((hf.comp_homeomorph (Homeomorph.addRight (h • v))).sub hf).smul_left

theorem ae_zero_off {D K : Set (Space d)} (v : Space d) (h : ℝ)
    (hshift : D ⊆ Translation.domain (h • v) D) {f : Space d → E}
    (hz : ∀ᵐ x ∂volume.restrict D, x ∉ K → f x = 0) :
    ∀ᵐ x ∂volume.restrict D, x ∉ K ∪ Translation.domain (h • v) K → raw v h f x = 0 := by
  have ht := (Translation.preserving (h • v) D).quasiMeasurePreserving.ae hz
  filter_upwards [hz, ae_restrict_of_ae_restrict_of_subset hshift ht] with x hx ht
  intro hn
  have h₁ : x ∉ K := fun he => hn (Or.inl he)
  have h₂ : x + h • v ∉ K := fun he => hn (Or.inr he)
  rw [raw, ht h₂, hx h₁, sub_self, smul_zero]

theorem hasH1Gradient {D S : Set (Space d)} {f : Space d → ℝ} {G : Space d → Space d}
    (hf : HasH1Gradient D f G) (v : Space d) (h : ℝ) (hSD : S ⊆ D)
    (hshift : S ⊆ Translation.domain (h • v) D) :
    HasH1Gradient S (raw v h f) (raw v h G) :=
  (((hf.translate (h • v)).restrict hshift).sub (hf.restrict hSD)).smul h⁻¹

end HotSpots.WeakDifference
