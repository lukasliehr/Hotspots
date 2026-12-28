import HotSpots.Spectrum.Dirichlet.SubspaceInverse
import HotSpots.Spectrum.Dirichlet.DirichletSpectrum
import HotSpots.Heat.Semigroup.TruncationTests

/-! The actual inverse of the shifted Dirichlet operator below its first value. -/
noncomputable section
set_option autoImplicit false
open MeasureTheory Set Filter
namespace HotSpots.Dirichlet
open WeightedSobolev
variable {d : ℕ} {D : Set (Space d)} (W : Weight D) (hd : 0 < d)
  (ho : IsOpen D) (hb : Bornology.IsBounded D) (hc : Convex ℝ D) (hn : D.Nonempty)

theorem spectral_lower_bound (u : space W) :
    value W hd ho hb hc hn 0 * ‖inclusion W u‖ ^ 2 ≤ Variational.energy (inclusion W) u u := by
  rw [inclusion_energy]
  exact ground_lower_bound W hd ho hb hc hn u

def inverseLift (μ : ℝ) (hμ : 0 ≤ μ) (hgap : μ < value W hd ho hb hc hn 0) :
    ScalarL2 W →L[ℝ] space W :=
  subspaceInverseLift W (space W) hμ hgap (ground_lower_bound W hd ho hb hc hn)

def inverse (μ : ℝ) (hμ : 0 ≤ μ) (hgap : μ < value W hd ho hb hc hn 0) :
    ScalarL2 W →L[ℝ] ScalarL2 W :=
  (inclusion W).comp (inverseLift W hd ho hb hc hn μ hμ hgap)

theorem inverseLift_variational (μ : ℝ) (hμ : 0 ≤ μ) (hgap : μ < value W hd ho hb hc hn 0)
    (f : ScalarL2 W) (v : space W) :
    energy W (inverseLift W hd ho hb hc hn μ hμ hgap f).val v.val -
      μ * inner ℝ (inverse W hd ho hb hc hn μ hμ hgap f) (scalarMap W v.val) =
        inner ℝ f (scalarMap W v.val) :=
  subspace_inverse_variational W (space W) hμ hgap (ground_lower_bound W hd ho hb hc hn) f v

theorem inverseLift_unique (μ : ℝ) (hμ : 0 ≤ μ) (hgap : μ < value W hd ho hb hc hn 0)
    (f : ScalarL2 W) (u : space W)
    (hu : ∀ v : space W, energy W u.val v.val -
      μ * inner ℝ (scalarMap W u.val) (scalarMap W v.val) = inner ℝ f (scalarMap W v.val)) :
    u = inverseLift W hd ho hb hc hn μ hμ hgap f :=
  subspace_inverse_unique W (space W) hμ hgap (ground_lower_bound W hd ho hb hc hn) f u hu

theorem inverse_norm_le (μ : ℝ) (hμ : 0 ≤ μ) (hgap : μ < value W hd ho hb hc hn 0)
    (f : ScalarL2 W) :
    ‖inverse W hd ho hb hc hn μ hμ hgap f‖ ≤ ‖f‖ / (value W hd ho hb hc hn 0 - μ) :=
  subspace_inverse_norm_le W (space W) hμ hgap (ground_lower_bound W hd ho hb hc hn) f

theorem inverse_nonnegative (μ : ℝ) (hμ : 0 ≤ μ) (hgap : μ < value W hd ho hb hc hn 0)
    (f : ScalarL2 W) (hf : ∀ᵐ x ∂W.measure, 0 ≤ f x) :
    ∀ᵐ x ∂W.measure, 0 ≤ inverse W hd ho hb hc hn μ hμ hgap f x := by
  let u := inverseLift W hd ho hb hc hn μ hμ hgap f
  let v : space W := ⟨negativePart W ho hb hc hn u.val, negativePart_mem_space W ho hb hc hn u.2⟩
  have he := inverseLift_variational W hd ho hb hc hn μ hμ hgap f v
  have hi := negativePart_inner W ho hb hc hn u.val
  have hE := negativePart_energy W ho hb hc hn u.val
  have hrhs := OrderL2.inner_nonneg f (scalarMap W v.val) hf (negativePart_nonneg W ho hb hc hn u.val)
  have hbnd := ground_lower_bound W hd ho hb hc hn v
  change energy W u.val v.val - μ * inner ℝ (scalarMap W u.val) (scalarMap W v.val) =
    inner ℝ f (scalarMap W v.val) at he
  change inner ℝ (scalarMap W u.val) (scalarMap W v.val) = -‖scalarMap W v.val‖ ^ 2 at hi
  change energy W u.val v.val = -energy W v.val v.val at hE
  have hle : (value W hd ho hb hc hn 0 - μ) * ‖scalarMap W v.val‖ ^ 2 ≤ 0 := by
    nlinarith
  have hz : ‖scalarMap W v.val‖ ^ 2 = 0 :=
    (mul_eq_zero.mp (le_antisymm hle (mul_nonneg (sub_pos.mpr hgap).le (sq_nonneg _)))).resolve_left
      (sub_pos.mpr hgap).ne'
  exact nonneg_of_negativePart_zero W ho hb hc hn u.val (norm_eq_zero.mp (sq_eq_zero_iff.mp hz))

theorem inverse_order (μ : ℝ) (hμ : 0 ≤ μ) (hgap : μ < value W hd ho hb hc hn 0)
    (f g : ScalarL2 W) (hfg : ∀ᵐ x ∂W.measure, f x ≤ g x) :
    ∀ᵐ x ∂W.measure, inverse W hd ho hb hc hn μ hμ hgap f x ≤
      inverse W hd ho hb hc hn μ hμ hgap g x := by
  have hdiff : ∀ᵐ x ∂W.measure, 0 ≤ (g - f) x := by
    filter_upwards [hfg, Lp.coeFn_sub g f] with x hx he
    rw [he, Pi.sub_apply]
    exact sub_nonneg.mpr hx
  have hout := inverse_nonnegative W hd ho hb hc hn μ hμ hgap (g - f) hdiff
  rw [map_sub] at hout
  filter_upwards [hout, Lp.coeFn_sub (inverse W hd ho hb hc hn μ hμ hgap g)
    (inverse W hd ho hb hc hn μ hμ hgap f)] with x hx he
  rw [he, Pi.sub_apply] at hx
  exact sub_nonneg.mp hx
end HotSpots.Dirichlet

