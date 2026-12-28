import AFTD.Prelude
import AFTD.Kb.Tcs.AlternatingTverbergPaddingIndices
import AFTD.Kb.Tcs.AlternatingTverbergHalfspaceWitness
import AFTD.Kb.Tcs.OrderTypeHomogeneousSmoothing
import AFTD.Kb.GameTheoryEconomics.TotalPreorder
import AFTD.Kb.Tcs.IsOrderTypeHomogeneous
import AFTD.Kb.GameTheoryEconomics.LinearOrderToTotalPreorder
import AFTD.Kb.Tcs.AlternatingTverbergTolerant

/-!
# alternating_tverberg_padding_failure

Topic: combinatorics   Node: 41a77a2ec5c2

Provenance: helper lemma. OP-4489, arXiv:2612.40327, Question 1. Helper for the tolerance increment and the order-type homogeneous insertion argument.

For d+1 ≤ n and 2 ≤ m ≤ r, failure of tolerance t for m classes on n points implies failure for r classes on n+(⌊n/m⌋+1)(r−m) points.
-/

set_option maxHeartbeats 1200000

/-- For d+1 ≤ n and 2 ≤ m ≤ r, failure of tolerance t for m classes on n points implies failure for r classes on n+(⌊n/m⌋+1)(r−m) points. -/
theorem alternating_tverberg_padding_failure {d r m t n : ℕ} (hd : d+1 ≤ n)
    (hm : 2 ≤ m) (hr : m ≤ r) (h : ¬ alternating_tverberg_tolerant d m t n) :
    ¬ alternating_tverberg_tolerant d r t (n+(n/m+1)*(r-m)) := by
  classical
  let N := n+(n/m+1)*(r-m)
  obtain ⟨p,Y,L,b,hp,hY,he,hg⟩ := alternating_tverberg_halfspace_witness hm h
  obtain ⟨f,π,hπ,hf,hres⟩ := alternating_tverberg_padding_indices (by omega : 0 < n) hm hr
  have hs : Function.Surjective π := fun k => ⟨f k,hf k⟩
  let H (i : Fin m) := {x : Fin d → ℝ | b i < L i x}
  let U (l : Fin N) := ⋂ i : Fin m, if p (π l) ∈ H i then H i else Set.univ
  have ho : ∀ l, IsOpen (U l) := by
    intro l
    apply isOpen_iInter_of_finite
    intro i
    split
    · exact isOpen_lt continuous_const (L i).continuous
    · exact isOpen_univ
  have hu (l) : p (π l) ∈ U l := by
    apply Set.mem_iInter.mpr
    intro i
    split
    · assumption
    · trivial
  obtain ⟨q,hq,hU⟩ := order_type_homogeneous_smoothing hd p hp π hπ hs U ho hu
  intro ht
  obtain ⟨x,hx⟩ := ht q hq (Y.image f) (Finset.card_image_le.trans hY)
  obtain ⟨i,hi⟩ := he x
  let a : Fin r := ⟨r-m+i.val,by omega⟩
  have hc : Convex ℝ (H i) := convex_halfSpace_gt (L i).toLinearMap.isLinear (b i)
  apply not_lt.mpr hi
  refine convexHull_min ?_ hc (Set.mem_iInter.mp hx a)
  rintro _ ⟨j,⟨hj,hj'⟩, rfl⟩
  obtain ⟨k,rfl,hk⟩ := hres j i hj
  have hv := Set.mem_iInter.mp (hU (f k)) i
  have hu' : p (π (f k)) ∈ H i := by
    rw [hf]
    exact hg k i hk (fun hky => hj' (Finset.mem_image.mpr ⟨k,hky,rfl⟩))
  rw [if_pos hu'] at hv
  exact hv
