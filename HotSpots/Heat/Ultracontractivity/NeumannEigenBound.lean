import HotSpots.Heat.Ultracontractivity.EigenHeatBound
import HotSpots.Heat.Ultracontractivity.ClosureEssentialNorm
import HotSpots.Spectrum.Forms.WeightedEigenfunctionBridge

/-! Explicit essential bounds for every weighted Neumann eigenfunction. -/

noncomputable section
set_option autoImplicit false
open MeasureTheory Set Metric
open scoped NNReal ENNReal

namespace HotSpots.WeightedSobolev

variable {d : ℕ} {K : Set (Space d)}
variable (W : Weight K) [IsFiniteMeasure (volume.restrict K)]
variable (hd : 0 < d) (hK : volume.restrict K ≠ 0)
  (ho : IsOpen K) (hb : Bornology.IsBounded K) (hc : Convex ℝ K) (hn : K.Nonempty)
  {a : Space d} {r R : ℝ} (hr : 0 < r) (hrR : r ≤ R)
  (hinner : ball a r ⊆ K) (houter : closure K ⊆ closedBall a R)
  {ν : ℝ} {u : graph (W.normalize hK)} (hu : IsFormEigenfunction (W.normalize hK) ν u)

include hd ho hb hc hn hr hrR hinner houter hu in
theorem neumann_eigen_ae_norm_bound :
    ∀ᵐ x ∂(W.normalize hK).measure, ‖scalarMap (W.normalize hK) u x‖ ≤
      (Real.exp 1 * ConvexDomain.nashConstant W r R * (ν + 1)) ^ ((d : ℝ) / 4) *
        ‖scalarMap (W.normalize hK) u‖ := by
  apply OrderL2.eigen_ae_norm_bound_of_heat
    (T := fun t f => neumannHeat (W.normalize hK) hd ho hb hc hn t f)
  · exact_mod_cast hd
  · exact ConvexDomain.nashConstant_pos W hK hr hrR
  · exact form_eigenvalue_nonneg (W.normalize hK) hu
  · intro t
    exact Variational.heatOperator_eigenvector _ _ _ t hu
  · intro t ht
    exact neumannHeat_two_infinity W hd hK ho hb hc hn hr hrR hinner houter t ht _

include hd ho hb hc hn hr hrR hinner houter hu in
theorem neumann_eigen_eLpNorm_bound :
    eLpNorm (scalarMap (W.normalize hK) u) (⊤ : ENNReal) (W.normalize hK).measure ≤
      ENNReal.ofReal ((Real.exp 1 * ConvexDomain.nashConstant W r R * (ν + 1)) ^ ((d : ℝ) / 4) *
        ‖scalarMap (W.normalize hK) u‖) :=
  OrderL2.eLpNorm_top_of_ae_norm_bound _ _
    (neumann_eigen_ae_norm_bound W hd hK ho hb hc hn hr hrR hinner houter hu)

include hd ho hb hc hn hr hrR hinner houter hu in
theorem neumann_eigen_memLp_top :
    MemLp (scalarMap (W.normalize hK) u) (⊤ : ENNReal) (W.normalize hK).measure :=
  OrderL2.memLp_top_of_ae_norm_bound _ _
    (neumann_eigen_ae_norm_bound W hd hK ho hb hc hn hr hrR hinner houter hu)

include hd ho hb hc hn hr hrR hinner houter in
theorem weak_neumann_eigen_eLpNorm_bound {f : Space d → ℝ}
    (hf : Weighted.IsEigenfunction (W.normalize hK) ν f) :
    eLpNorm f (⊤ : ENNReal) (W.normalize hK).measure ≤
      ENNReal.ofReal ((Real.exp 1 * ConvexDomain.nashConstant W r R * (ν + 1)) ^ ((d : ℝ) / 4) *
        (eLpNorm f 2 (W.normalize hK).measure).toReal) := by
  obtain ⟨v, hv, he⟩ := (isEigenfunction_iff (W.normalize hK)).mp hf
  have h := neumann_eigen_eLpNorm_bound W hd hK ho hb hc hn hr hrR hinner houter hv
  simpa only [Lp.norm_def, eLpNorm_congr_ae he] using h

include hd ho hb hc hn hr hrR hinner houter hu in
theorem neumann_eigen_closure_max_bound {f : Space d → ℝ}
    (hf : ContinuousOn f (closure K)) (hrep : scalarMap (W.normalize hK) u =ᵐ[(W.normalize hK).measure] f) :
    maxOn (closure K) (fun x => ‖f x‖) ≤
      (Real.exp 1 * ConvexDomain.nashConstant W r R * (ν + 1)) ^ ((d : ℝ) / 4) *
        ‖scalarMap (W.normalize hK) u‖ := by
  obtain ⟨x, hx, he⟩ := DomainBasics.maxOn_attained hb.isCompact_closure (hn.mono subset_closure) hf.norm
  rw [← he]
  apply DomainBasics.closure_norm_le_of_ae ho hf _ x hx
  apply (W.normalize hK).ae_iff.mp
  filter_upwards [neumann_eigen_ae_norm_bound W hd hK ho hb hc hn hr hrR hinner houter hu, hrep] with y hy hfy
  rwa [← hfy]

end HotSpots.WeightedSobolev
