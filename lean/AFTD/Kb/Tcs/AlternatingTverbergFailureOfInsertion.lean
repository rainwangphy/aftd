import AFTD.Prelude
import AFTD.Kb.Tcs.AlternatingTverbergInsertionWitness
import AFTD.Kb.Tcs.AlternatingTverbergSpliceIndices
import AFTD.Kb.Tcs.OrderTypeHomogeneousSmoothing
import AFTD.Kb.Tcs.AlternatingTverbergTolerant
import AFTD.Kb.GameTheoryEconomics.TotalPreorder
import AFTD.Kb.GameTheoryEconomics.LinearOrderToTotalPreorder
import AFTD.Kb.Tcs.IsOrderTypeHomogeneous

/-!
# alternating_tverberg_failure_of_insertion

Topic: combinatorics   Node: 036ade30e405

Provenance: helper lemma. OP-4489, arXiv:2612.40327, Question 1. Helper for the tolerance increment and the order-type homogeneous insertion argument.

For r ≥ 2, an insertion witness of length n makes the tolerance guarantee fail at n+rt for every t.
-/

set_option maxHeartbeats 1200000

/-- For r ≥ 2, an insertion witness of length n makes the tolerance guarantee fail at n+rt for every t. -/
theorem alternating_tverberg_failure_of_insertion {d n r : ℕ} (hr : 2 ≤ r)
    (h : alternating_tverberg_insertion_witness d r n) (t : ℕ) :
    ¬ alternating_tverberg_tolerant d r t (n+r*t) := by
  classical
  obtain ⟨m,p,f,L,b,site,c,hd,hp,he,hg,hs⟩ := h
  obtain ⟨π,g,Y,hπ,hπ',hY,hy⟩ := alternating_tverberg_splice_indices (t := t) hr f site c
  let H (i : Fin r) := {x : Fin d → ℝ | b i < L i x}
  let U (l : Fin (m+r*t)) := ⋂ i : Fin r, if p (π l) ∈ H i then H i else Set.univ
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
  obtain ⟨q,hq,hU⟩ := order_type_homogeneous_smoothing hd p hp π hπ hπ' U ho hu
  have hq' : is_order_type_homogeneous d (n+r*t) (q ∘ g) := by
    rcases hq with hq|hq
    · exact Or.inl fun a => hq (a.trans g)
    · exact Or.inr fun a => hq (a.trans g)
  intro ht
  obtain ⟨x,hx⟩ := ht _ hq' Y hY
  obtain ⟨i,hi⟩ := he x
  have hc : Convex ℝ (H i) := convex_halfSpace_gt (L i).toLinearMap.isLinear (b i)
  apply not_lt.mpr hi
  refine convexHull_min ?_ hc (Set.mem_iInter.mp hx i)
  rintro _ ⟨j, ⟨hj,hj'⟩, rfl⟩
  have hm : p (π (g j)) ∈ H i := by
    rcases hy j hj' with ⟨a,ha,ha'⟩|⟨ha,ha'⟩
    · rw [ha]
      exact hg a i (ha'.symm.trans hj)
    · rw [ha]
      exact hs i fun h => ha' (hj.trans (congrArg Fin.val h))
  have hv := Set.mem_iInter.mp (hU (g j)) i
  rwa [if_pos hm] at hv
