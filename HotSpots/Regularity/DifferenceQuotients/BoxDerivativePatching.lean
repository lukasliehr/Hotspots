import HotSpots.Regularity.DifferenceQuotients.HalfBoxDifference
import HotSpots.Regularity.DifferenceQuotients.WeakPartialExhaustion

/-! The interior converse in every coordinate, and actual convex-domain
patching with the already constructed countable Hilbert basis. -/
noncomputable section
set_option autoImplicit false
open MeasureTheory Set Filter
open scoped Topology

namespace HotSpots.Rectangles
variable {n : ℕ} {r R : ℝ}

theorem fullBox_difference_converse (hr : 0 < r) (hrR : r ≤ R)
    (f : Lp ℝ 2 (volume.restrict (fullBox (n + 1) R))) (a : Fin (n + 1))
    {ε C : ℝ} (hε : 0 < ε)
    (hC : ∀ h : ℝ, 0 < h → h < ε →
      ‖L2Translation.domainDifference (fullBox (n + 1) r) (box_open _ _).measurableSet f
        (EuclideanSpace.single a 1) h‖ ≤ C) :
    ∃ g : Lp ℝ 2 (volume.restrict (fullBox (n + 1) r)),
      HasWeakPartial (fullBox (n + 1) r) (EuclideanSpace.single a 1) f g ∧ ‖g‖ ≤ C :=
  WeakPartial.exists_of_uniform_local_bound (Nat.succ_pos n) (box_open _ _) (box_bounded _ _)
    (box_convex _ _) (box_nonempty (fun _ => by linarith)) (box_open _ _).measurableSet
    (box_subset (fun _ => by linarith) (fun _ => hrR)) f (EuclideanSpace.single a 1) hε hC

end HotSpots.Rectangles

namespace HotSpots.WeakPartial
variable {d : ℕ} {D : Set (Space d)} {v : Space d}

theorem exists_on_convex_exhaustion
    (hd : 0 < d) (ho : IsOpen D) (hb : Bornology.IsBounded D) (hc : Convex ℝ D) (hn : D.Nonempty)
    (f : Scalar D) {Dj : ℕ → Set (Space d)}
    (hj : ∀ j, MeasurableSet (Dj j)) (hsub : ∀ j, Dj j ⊆ D)
    (hcompact : ∀ K : Set (Space d), IsCompact K → K ⊆ D → ∀ᶠ j in atTop, K ⊆ Dj j)
    (g : ∀ j, Scalar (Dj j)) (hg : ∀ j, HasWeakPartial (Dj j) v f (g j))
    {C : ℝ} (hC : ∀ j, ‖g j‖ ≤ C) :
    ∃ G : Scalar D, HasWeakPartial D v f G ∧ ‖G‖ ≤ C :=
  exists_on_exhaustion (Sobolev.convexSpectrum hd ho hb hc hn).basis f hj hsub hcompact g hg hC

end HotSpots.WeakPartial
