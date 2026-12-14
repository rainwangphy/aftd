import AFTD.Prelude
import AFTD.Kb.Tcs.Op3440ScoredExteriorCircumference
import AFTD.Kb.Tcs.Op3440CycleLengthByGaps
import AFTD.Kb.Tcs.Op3440DetourCummerbundSeventyFour
import AFTD.Kb.Tcs.SimpleGraphIsKConnected

/-!
# op3440_mixed_intersection_endpoint_scores

Topic: graphs   Node: 6a917be6fde3

Provenance: original. Related work: OP-3440, arXiv:2612.14683, Conjecture 1. Theorem 1 treats k through seven. Extends the two-level criterion op3440_mixed_intersection_graded_set to arbitrarily many endpoint scores using a disjoint-leg exchange. Compare arXiv:2606.03696 on attachments to components and arXiv:0905.1394 for degree bounds. Experiments 61213 and 61214.

Let P and C be any longest simple path and any longest simple cycle in a finite k-connected graph with k≥2. Let T be outside C, with nonnegative integer vertex scores W. Let s,h,n,L be nonnegative integers, with 2≤n≤|T| and s+2h+2≤2n. For each i from 0 to h−1 at least n elements of T have score above i. Any distinct x,y in T admit a simple path within T of length at least s+W(x)+W(y). Every L+1 consecutive vertices of P meet C. Suppose (k−1)(L+1) plus twice the sum over those i of the smaller of k and the number of vertices of T with score at most i is strictly less than k(s+2h+2). Then P and C have at least k common vertices.
-/

open Finset in
theorem op3440_mixed_intersection_endpoint_scores {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) (k : ℕ) (hk : 2 ≤ k) (hG : simple_graph_is_k_connected G k)
    {u v w : V} (P : G.Walk u v) (hP : P.IsPath)
    (hPmax : ∀ (x y : V) (Q : G.Walk x y), Q.IsPath → Q.length ≤ P.length)
    (C : G.Walk w w) (hC : C.IsCycle)
    (hCmax : ∀ (x : V) (D : G.Walk x x), D.IsCycle → D.length ≤ C.length)
    (T : Finset V) (ht : ∀ v ∈ T, v ∉ C.support)
    (W : V → ℕ) (s h n : ℕ) (hn : 2 ≤ n) (hn' : n ≤ T.card) (hs : s+2*h+2 ≤ 2*n)
    (ha : ∀ i ∈ range h, n ≤ (T.filter fun v => i < W v).card)
    (hl : ∀ x ∈ T, ∀ y ∈ T, x ≠ y →
      ∃ p : G.Walk x y, p.IsPath ∧ (∀ z ∈ p.support, z ∈ T) ∧ s + W x + W y ≤ p.length)
    (L : ℕ) (hgap : ∀ i : ℕ, i+L ≤ P.length →
      ∃ j : ℕ, i ≤ j ∧ j ≤ i+L ∧ P.getVert j ∈ C.support)
    (hcost : (k-1)*(L+1) + 2*∑ i ∈ range h, min k (T \ T.filter (fun v => i < W v)).card <
      (s+2*h+2)*k) :
    k ≤ {x : V | x ∈ P.support ∧ x ∈ C.support}.ncard := by
  classical
  by_contra! hlt
  have hc := op3440_scored_exterior_circumference G k hk hG C hC hCmax T ht W s
    h n hn hn' hs ha hl
  have hi : ∃ x ∈ P.support, x ∈ C.support := by
    have h1 := op3440_detour_cummerbund_seventy_four G k hk hG P hP hPmax C hC hCmax
    have h2 : 0 < {x : V | x ∈ P.support ∧ x ∈ C.support}.ncard := by omega
    exact Set.nonempty_of_ncard_ne_zero h2.ne'
  have h1 := op3440_cycle_length_by_gaps G P hP hPmax C hC hi L hgap
  have h2 := h1.trans (Nat.mul_le_mul_right (L+1) (Nat.le_sub_one_of_lt hlt))
  omega
