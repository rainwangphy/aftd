import AFTD.Prelude
import AFTD.Kb.Tcs.Op3440RootedGapSum
import AFTD.Kb.Tcs.Op3440RootedCapacityReserve
import AFTD.Kb.Tcs.Op3440CyclicTerminalLosses
import AFTD.Kb.Tcs.Op3440DetourCummerbundSeventyFour
import AFTD.Kb.Tcs.SimpleGraphIsKConnected

/-!
# op3440_mixed_intersection_rooted_losses

Topic: graphs   Node: 75ff8aede908

Provenance: original. Related work: OP-3440, arXiv:2612.14683, Conjecture 1 and Theorem 1. Compare arXiv:2611.07145, Lemma 7 and op3440_mixed_intersection_endpoint_scores. Experiments 61484, 61487, 61488 and 61494 on terminal losses and clique modules.

Let G be a finite k-connected simple graph with k≥2. Let P from u to v be any longest simple path and C any longest simple cycle, maximized over all ends and base points respectively. Let Y be a set of m≥k cycle vertices. Take nonnegative integers b,d, vertex weights U,R and ordered vertex pair losses L. Every simple path from a cycle vertex x to a different cycle vertex y using only vertices of P and meeting C only at its ends has length at most R(x)+U(y)+1. Every simple path from a cycle vertex x to v using only vertices of P and meeting C only at x has length at most R(x)+d. Write W(x)=U(x)+R(x). Suppose W is at least b on Y and at most b on other cycle vertices. For distinct x,y in Y with L(x,y)<W(x), suppose there exists a simple x to y path of length at least W(x)+1−L(x,y) meeting C only at its ends. For every map j on vertices restricting to a single cyclic permutation of Y, require d plus the sum over x in Y of L(x,j(x)) to be strictly less than (m+1−k)(b+1). Then P and C have at least k common vertices.
-/

open Finset in
theorem op3440_mixed_intersection_rooted_losses {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) (k : ℕ) (hk : 2 ≤ k) (hG : simple_graph_is_k_connected G k)
    {u v w : V} (P : G.Walk u v) (hP : P.IsPath)
    (hPmax : ∀ (x y : V) (Q : G.Walk x y), Q.IsPath → Q.length ≤ P.length)
    (C : G.Walk w w) (hC : C.IsCycle)
    (hCmax : ∀ (x : V) (D : G.Walk x x), D.IsCycle → D.length ≤ C.length)
    (Y : Finset V) (hy : k ≤ Y.card) (hc : ∀ x ∈ Y, x ∈ C.support)
    (b : ℕ)
    (U R : V → ℕ) (d : ℕ)
    (hw : ∀ x ∈ C.support, ∀ y ∈ C.support, x ≠ y → ∀ Q : G.Walk x y,
      Q.IsPath → Q.support ⊆ P.support →
      (∀ z ∈ Q.support, z ∈ C.support → z = x ∨ z = y) → Q.length ≤ R x + U y + 1)
    (ht : ∀ x ∈ C.support, ∀ Q : G.Walk x v, Q.IsPath → Q.support ⊆ P.support →
      (∀ z ∈ Q.support, z ∈ C.support → z = x) → Q.length ≤ R x + d)
    (hin : ∀ x ∈ Y, b ≤ U x + R x)
    (hout : ∀ x ∈ C.support, x ∉ Y → U x + R x ≤ b)
    (L : V → V → ℕ)
    (hear : ∀ x ∈ Y, ∀ y ∈ Y, x ≠ y → L x y < U x + R x → ∃ Q : G.Walk x y, Q.IsPath ∧
      U x + R x + 1 ≤ Q.length + L x y ∧ ∀ z ∈ Q.support, z ∈ C.support → z = x ∨ z = y)
    (hloss : ∀ j : V → V, (∀ x ∈ Y, j x ∈ Y) → Set.InjOn j ↑Y →
      (∀ A ⊂ Y, A.Nonempty → ∃ x ∈ A, j x ∉ A) →
      d + (∑ x ∈ Y, L x (j x)) < (Y.card+1-k)*(b+1)) :
    k ≤ {x : V | x ∈ P.support ∧ x ∈ C.support}.ncard := by
  classical
  have hi : ∃ x ∈ P.support, x ∈ C.support := by
    have h := op3440_detour_cummerbund_seventy_four G k hk hG P hP hPmax C hC hCmax
    exact Set.nonempty_of_ncard_ne_zero (show {x : V | x ∈ P.support ∧ x ∈ C.support}.ncard ≠ 0 by omega)
  let S := P.support.toFinset ∩ C.support.toFinset
  have hs : ∀ x, x ∈ S ↔ x ∈ P.support ∧ x ∈ C.support := by simp [S]
  have heq : {x : V | x ∈ P.support ∧ x ∈ C.support}.ncard = S.card := by
    rw [Set.ncard_eq_toFinset_card]
    congr 1
    ext x
    exact (by simpa using (hs x).symm)
  rw [heq]
  by_contra! hlt
  have h1 : C.length ≤ (∑ x ∈ S, (U x+R x+1)) + d := op3440_rooted_gap_sum G P hP hPmax C hC hi U R d hw ht
  have h2 := op3440_rooted_capacity_reserve S Y k b hlt hy (fun x => U x+R x) hin (fun x h => hout _ ((hs x).mp h).2)
  obtain ⟨j,hj,hinj,hcycle,h3⟩ := op3440_cyclic_terminal_losses G C hC hCmax Y (hk.trans hy) hc (fun x => U x+R x) L hear
  have h4 := hloss j hj hinj hcycle
  omega
