import HotSpots.Regularity.DifferenceQuotients.WeakPartial

/-! The single-direction weak derivative is an actual closed Hilbert graph. -/
noncomputable section
set_option autoImplicit false
open MeasureTheory Set Filter
open scoped Topology

namespace HotSpots.WeakPartial
variable {d : ℕ} {D : Set (Space d)}

abbrev Scalar (D : Set (Space d)) := Lp ℝ 2 (volume.restrict D)
abbrev Ambient (D : Set (Space d)) := WithLp 2 (Scalar D × Scalar D)

def testValue (φ : Sobolev.Test D) : Scalar D := (test_memLp φ.smooth φ.compact).toLp φ

theorem testValue_ae (φ : Sobolev.Test D) : testValue φ =ᵐ[volume.restrict D] φ :=
  (test_memLp φ.smooth φ.compact).coeFn_toLp

theorem inner_testValue (f : Scalar D) (φ : Sobolev.Test D) :
    inner ℝ f (testValue φ) = ∫ x in D, f x * φ x := by
  rw [L2.inner_def]
  apply integral_congr_ae
  filter_upwards [testValue_ae φ] with x hx
  simp only [hx, RCLike.inner_apply, conj_trivial, mul_comm]

theorem inner_testPartial (f : Scalar D) (φ : Sobolev.Test D) (v : Space d) :
    inner ℝ f (φ.scalar v) = ∫ x in D, f x * fderiv ℝ φ x v := by
  rw [L2.inner_def]
  apply integral_congr_ae
  filter_upwards [(test_fderiv_memLp (K := D) φ.smooth φ.compact v).coeFn_toLp] with x hx
  change inner ℝ (f x) ((test_fderiv_memLp φ.smooth φ.compact v).toLp (fun y => fderiv ℝ φ y v) x) = _
  simp only [hx, RCLike.inner_apply, conj_trivial, mul_comm]

theorem pairing_iff (f g : Scalar D) (v : Space d) :
    HasWeakPartial D v f g ↔ ∀ φ : Sobolev.Test D,
      inner ℝ f (φ.scalar v) + inner ℝ g (testValue φ) = 0 := by
  simp only [inner_testPartial, inner_testValue, add_eq_zero_iff_eq_neg]
  exact ⟨fun h => h.2.2, fun h => ⟨Lp.memLp f, Lp.memLp g, h⟩⟩

def functional (v : Space d) (φ : Sobolev.Test D) : Ambient D →L[ℝ] ℝ :=
  (innerSL ℝ (φ.scalar v)).comp (WithLp.fstL 2 ℝ (Scalar D) (Scalar D)) +
    (innerSL ℝ (testValue φ)).comp (WithLp.sndL 2 ℝ (Scalar D) (Scalar D))

theorem functional_apply (v : Space d) (φ : Sobolev.Test D) (u : Ambient D) :
    functional v φ u = inner ℝ u.fst (φ.scalar v) + inner ℝ u.snd (testValue φ) := by
  change inner ℝ (φ.scalar v) u.fst + inner ℝ (testValue φ) u.snd = _
  rw [real_inner_comm (φ.scalar v), real_inner_comm (testValue φ)]

def graph (D : Set (Space d)) (v : Space d) : Submodule ℝ (Ambient D) :=
  ⨅ φ : Sobolev.Test D, (functional v φ).ker

theorem mem_graph_iff (v : Space d) (u : Ambient D) :
    u ∈ graph D v ↔ HasWeakPartial D v u.fst u.snd := by
  simp only [graph, Submodule.mem_iInf, LinearMap.mem_ker, ContinuousLinearMap.coe_coe,
    functional_apply, pairing_iff]

theorem graph_isClosed (D : Set (Space d)) (v : Space d) :
    IsClosed (graph D v : Set (Ambient D)) := by
  simp only [graph, Submodule.coe_iInf]
  exact isClosed_iInter fun φ => (functional v φ).isClosed_ker

instance graph_completeSpace (D : Set (Space d)) (v : Space d) : CompleteSpace (graph D v) :=
  (graph_isClosed D v).completeSpace_coe

/-- Closing the test identities needs only strong convergence of the two scalar classes. -/
theorem closed_under_limits {ι : Type*} {l : Filter ι} [l.NeBot]
    {f g : ι → Scalar D} {F G : Scalar D} {v : Space d}
    (h : ∀ i, HasWeakPartial D v (f i) (g i)) (hf : Tendsto f l (𝓝 F)) (hg : Tendsto g l (𝓝 G)) :
    HasWeakPartial D v F G := by
  apply (pairing_iff F G v).mpr
  intro φ
  have ht : Tendsto (fun i => inner ℝ (f i) (φ.scalar v) + inner ℝ (g i) (testValue φ)) l
      (𝓝 (inner ℝ F (φ.scalar v) + inner ℝ G (testValue φ))) :=
    (hf.inner tendsto_const_nhds).add (hg.inner tendsto_const_nhds)
  exact tendsto_nhds_unique ht (by
    convert (tendsto_const_nhds (x := (0 : ℝ)) : Tendsto (fun _ : ι => (0 : ℝ)) l (𝓝 0)) using 1
    funext i
    exact (pairing_iff (f i) (g i) v).mp (h i) φ)

end HotSpots.WeakPartial
