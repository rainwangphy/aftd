import AFTD.Prelude
import AFTD.Kb.Tcs.Op3440MixedIntersectionGradedSet
import AFTD.Kb.Tcs.Op3440MixedIntersectionGradedExterior
import AFTD.Kb.Tcs.Op3440ExteriorSetCircumference
import AFTD.Kb.Tcs.Op3440ExternalPathCircumference
import AFTD.Kb.Tcs.Op3440FixedPathCycleThreeFifths
import AFTD.Kb.Tcs.Op3440FixedPathCycleSeparatorBound
import AFTD.Kb.Tcs.Op3440ZonePairBlocker
import AFTD.Kb.Tcs.TwoDisjointPathsOfAvoidsOne
import AFTD.Kb.Tcs.Op3440KConnectedLongestCycleLengthGt
import AFTD.Kb.Tcs.SimpleGraphIsKConnected
import AFTD.Kb.Tcs.Op3440CycleLengthByGaps
import AFTD.Kb.Tcs.Op3440DetourCummerbundSeventyFour

/-!
# op3440_long_exterior_witness

Topic: graphs   Node: e6747d7cc227

Provenance: helper lemma. For OP-3440, arXiv:2612.14683, Conjecture 1. Extend the exterior fan argument of op3440_external_path_circumference by charging both ends of a position interval. Compare arXiv:2611.07145, Lemma 7.

Let P and C be a longest simple path and a longest simple cycle in a finite k-connected graph with k≥2. If fewer than k vertices are common, there is a simple path Q whose vertices belong to P but not C such that (k−1)(length(Q)+1) is strictly less than the length of C, which is at most (k−1)(length(Q)+2). Lengths are in edges.
-/

open OP3440.Fans OP3440.Rect in
theorem op3440_long_exterior_witness {V : Type*} [Fintype V]
    (G : SimpleGraph V) (k : ℕ) (hk : 2 ≤ k) (hG : simple_graph_is_k_connected G k)
    {u v w : V} (P : G.Walk u v) (hP : P.IsPath)
    (hPmax : ∀ (x y : V) (Q : G.Walk x y), Q.IsPath → Q.length ≤ P.length)
    (C : G.Walk w w) (hC : C.IsCycle)
    (hCmax : ∀ (x : V) (D : G.Walk x x), D.IsCycle → D.length ≤ C.length)
    (hlt : {x : V | x ∈ P.support ∧ x ∈ C.support}.ncard < k) :
    ∃ (a b : V) (Q : G.Walk a b), Q.IsPath ∧ Q.support ⊆ P.support ∧
      (∀ v ∈ Q.support, v ∉ C.support) ∧ (k-1)*(Q.length+1) < C.length ∧
      C.length ≤ (k-1)*(Q.length+2) := by
  classical
  have hi : ∃ x ∈ P.support, x ∈ C.support := by
    have h1 := op3440_detour_cummerbund_seventy_four G k hk hG P hP hPmax C hC hCmax
    have h2 : 0 < {x : V | x ∈ P.support ∧ x ∈ C.support}.ncard := by omega
    exact Set.nonempty_of_ncard_ne_zero h2.ne'
  have hex : ∃ n : ℕ, C.length ≤ (k-1)*(n+2) := by
    refine ⟨C.length,?_⟩
    have h := Nat.mul_le_mul_right (C.length+2) (show 1 ≤ k-1 by omega)
    rw [one_mul] at h
    omega
  let n := Nat.find hex
  have hn : C.length ≤ (k-1)*(n+2) := Nat.find_spec hex
  have hn' : (k-1)*(n+1) < C.length := by
    by_cases h0 : n = 0
    · have he := op3440_k_connected_longest_cycle_length_gt G k hk hG C hC hCmax
      rw [h0,zero_add,mul_one]
      omega
    have h := Nat.find_min hex (show n-1 < n by omega)
    rw [show n-1+2 = n+1 by omega] at h
    exact lt_of_not_ge h
  by_contra! hno
  have hgap : ∀ i : ℕ, i+n ≤ P.length →
      ∃ j : ℕ, i ≤ j ∧ j ≤ i+n ∧ P.getVert j ∈ C.support := by
    intro i he
    by_contra! h
    have hx := P.getVert_mem_support i
    have hy := P.getVert_mem_support (i+n)
    have hx' : pos P (P.getVert i) = i := by rw [pos_get hP,min_eq_left (by omega)]
    have hy' : pos P (P.getVert (i+n)) = i+n := by rw [pos_get hP,min_eq_left he]
    obtain ⟨q,hq,hl,hs⟩ := slice hP hx hy (by omega)
    have hq' : q.length = n := by omega
    have ho : ∀ x ∈ q.support, x ∉ C.support := by
      intro x hx
      obtain ⟨hx,h1,h2⟩ := hs x hx
      have h3 := h (pos P x) (by omega) (by omega)
      unfold pos at h3
      rwa [P.getVert_support_idxOf hx] at h3
    exact (hno _ _ q hq (fun _ h => (hs _ h).1) ho (by rwa [hq'])).not_ge (by rwa [hq'])
  have h1 := op3440_cycle_length_by_gaps G P hP hPmax C hC hi n hgap
  exact hn'.not_ge (h1.trans (Nat.mul_le_mul_right (n+1) (Nat.le_sub_one_of_lt hlt)))
