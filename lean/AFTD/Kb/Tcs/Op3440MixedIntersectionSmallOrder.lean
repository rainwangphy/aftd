import AFTD.Prelude
import AFTD.Kb.Tcs.Op3440MixedIntersectionOrder
import AFTD.Kb.Tcs.Op3440ExternalPathCircumference
import AFTD.Kb.Tcs.Op3440OffPathCycleScale
import AFTD.Kb.Tcs.Op3440LongestCycleLengthLeLongestPathLengthAddOne
import AFTD.Kb.Tcs.TwoDisjointPathsOfAvoidsOne
import AFTD.Kb.Tcs.Op3440ZonePairBlocker
import AFTD.Kb.Tcs.DisjointPathsAvoidingSmallCuts
import AFTD.Kb.Tcs.Op3440ParallelTrackSeparation
import AFTD.Kb.Tcs.Op3440FixedPathCycleThreeFifths
import AFTD.Kb.Tcs.Op3440FixedPathCycleSeparatorBound
import AFTD.Kb.Tcs.SimpleGraphIsKConnected
import AFTD.Kb.Tcs.Op3440KConnectedLongestCycleLengthGt

/-!
# op3440_mixed_intersection_small_order

Topic: graphs   Node: a6b30eef178d

Provenance: original. Related work: OP-3440, arXiv:2612.14683. Intermediate mixed order bound for the stronger rotation argument, related to arXiv:2611.07145, Lemma 9, on two cycles.

For any integer k ≥ 2 and any finite simple k-connected graph with fewer than 7(k−2) vertices, any longest path and any longest cycle share at least k vertices. Path and cycle lengths are maximized over all endpoints and base vertices respectively.
-/

theorem op3440_mixed_intersection_small_order {V : Type*} [Fintype V] (G : SimpleGraph V)
    (k : ℕ) (hk : 2 ≤ k) (hG : simple_graph_is_k_connected G k)
    {u v w : V} (P : G.Walk u v) (hP : P.IsPath)
    (hPmax : ∀ (x y : V) (Q : G.Walk x y), Q.IsPath → Q.length ≤ P.length)
    (C : G.Walk w w) (hC : C.IsCycle)
    (hCmax : ∀ (x : V) (D : G.Walk x x), D.IsCycle → D.length ≤ C.length)
    (hn : Fintype.card V < 7*(k-2)) :
    k ≤ {x : V | x ∈ P.support ∧ x ∈ C.support}.ncard := by
  classical
  by_contra! ht
  let S : Finset V := P.support.toFinset ∩ C.support.toFinset
  have hS : ∀ x, x ∈ S ↔ x ∈ P.support ∧ x ∈ C.support := by simp [S]
  have heq : {x : V | x ∈ P.support ∧ x ∈ C.support}.ncard = S.card := by
    rw [Set.ncard_eq_toFinset_card]
    congr 1
    ext x
    simp [hS]
  rw [heq] at ht
  have hf := OP3440.Fans.four_factor (P := P) (by omega) hG hC hCmax ⟨hP,hPmax⟩ hS ht
  have hp := OP3440.Fans.detour_strict (P := P) hk hG hC hCmax ⟨hP,hPmax⟩ hS ht
  have h0 := OP3440.Fans.union_count hP hC hS
  omega
