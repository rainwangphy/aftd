import AFTD.Prelude
import AFTD.Kb.Tcs.OrderTypeHomogeneousSmoothing
import AFTD.Kb.Tcs.IsOrderTypeHomogeneous
import AFTD.Kb.GameTheoryEconomics.LinearOrderToTotalPreorder
import AFTD.Kb.GameTheoryEconomics.TotalPreorder

/-!
# order_type_homogeneous_weak_smoothing

Topic: combinatorics   Node: fb330fc00f32

Provenance: helper lemma. OP-4489, arXiv:2612.40327, Question 1. Helper for the tolerance increment problem.

Suppose all ordered maximal affine determinants have the same weak sign and at least one has strict sign. The points can be perturbed within any prescribed open neighborhoods to an order-type homogeneous sequence.
-/

set_option maxHeartbeats 3000000
open OrderedSmoothing

/-- Suppose all ordered maximal affine determinants have the same weak sign and at least one has strict sign. The points can be perturbed within any prescribed open neighborhoods to an order-type homogeneous sequence. -/
theorem order_type_homogeneous_weak_smoothing {d m : ℕ}
    (p : Fin m → Fin d → ℝ) (s : ℝ)
    (hweak : ∀ f, StrictMono f → 0 ≤ OrderedSmoothing.minor s p f)
    (hbase : ∃ f, StrictMono f ∧ 0 < OrderedSmoothing.minor s p f)
    (U : Fin m → Set (Fin d → ℝ)) (ho : ∀ j, IsOpen (U j))
    (hmem : ∀ j, p j ∈ U j) :
    ∃ q : Fin m → Fin d → ℝ, is_order_type_homogeneous d m q ∧ ∀ j, q j ∈ U j := by
  classical
  obtain ⟨f₀,hf₀,hpos⟩ := hbase
  have hdm : d+1 ≤ m := by simpa using Fintype.card_le_of_injective _ hf₀.injective
  let W (q : Fin m → Fin d → ℝ) := (∀ i, q i ∈ U i) ∧ ∀ f, StrictMono f → 0 ≤ minor s q f
  let supp (q : Fin m → Fin d → ℝ) := { f | StrictMono f ∧ 0 < minor s q f }
  let A := { T | ∃ q, W q ∧ supp p ⊆ supp q ∧ T = supp q }
  have hA : A.Nonempty := ⟨supp p,p,⟨hmem,hweak⟩, Set.Subset.rfl, rfl⟩
  obtain ⟨T, ⟨q, ⟨hq,hn⟩, hinc,rfl⟩,hm⟩ := (Set.toFinite A).exists_maximal hA
  have hmax : ∀ z : Fin m → Fin d → ℝ, (∀ i, z i ∈ U i) →
      (∀ f, StrictMono f → 0 ≤ minor s z f) →
      (∀ f, StrictMono f → 0 < minor s q f → 0 < minor s z f) →
      ∀ f, StrictMono f → 0 < minor s z f → 0 < minor s q f := by
    intro z hz hz' hh f hf hv
    have hsub : supp q ⊆ supp z := fun g hg => ⟨hg.1, hh g hg.1 hg.2⟩
    have ht : supp z ⊆ supp q := hm ⟨z,⟨hz,hz'⟩,hinc.trans hsub,rfl⟩ hsub
    exact (ht (show f ∈ supp z from ⟨hf,hv⟩)).2
  have base : 0 < minor s q f₀ :=
    (hinc (show f₀ ∈ supp p from ⟨hf₀,hpos⟩)).2
  have hc := connected hdm (fun f => 0 < minor s q f) (propagate ho hq hn hmax)
  have hall (f : Fin (d+1) ↪o Fin m) : 0 < minor s q f :=
    (hc f f.strictMono).mpr ((hc f₀ hf₀).mp base)
  refine ⟨q, ?_, hq⟩
  rcases le_total 0 s with hs|hs
  · left
    intro f
    exact pos_of_mul_pos_right (hall f) hs
  · right
    intro f
    exact neg_of_mul_pos_right (hall f) hs
