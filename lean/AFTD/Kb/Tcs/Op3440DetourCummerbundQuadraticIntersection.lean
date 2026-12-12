import AFTD.Prelude
import AFTD.Kb.Tcs.Op3440FixedPathCycleSeparatorBound
import AFTD.Kb.Tcs.SimpleGraphIsKConnected
import AFTD.Kb.Tcs.Op3440KConnectedLongestCycleLengthGt
import AFTD.Kb.Tcs.Op3440LongestCycleLengthLeLongestPathLengthAddOne
import AFTD.Kb.GameTheoryEconomics.LinearOrderToTotalPreorder
import AFTD.Kb.GameTheoryEconomics.TotalPreorder

/-!
# op3440_detour_cummerbund_quadratic_intersection

Topic: graphs   Node: f510caabea86

Provenance: helper lemma. Specialization of op3440_fixed_path_cycle_separator_bound to the detour in arXiv:2612.14683, Conjecture 1.

In a finite k-connected simple graph with k at least 3, a longest path and a longest cycle with t common vertices satisfy k + t + 1 ≤ t².
-/

theorem op3440_detour_cummerbund_quadratic_intersection {V : Type*} [Fintype V] (G : SimpleGraph V)
    (k : ℕ) (hk : 3 ≤ k) (hG : simple_graph_is_k_connected G k)
    {u v w : V} (P : G.Walk u v) (hP : P.IsPath)
    (hPmax : ∀ (x y : V) (Q : G.Walk x y), Q.IsPath → Q.length ≤ P.length)
    (C : G.Walk w w) (hC : C.IsCycle)
    (hCmax : ∀ (x : V) (D : G.Walk x x), D.IsCycle → D.length ≤ C.length) :
    let t := {x : V | x ∈ P.support ∧ x ∈ C.support}.ncard
    k + t + 1 ≤ t ^ 2 := by
  have h1 := op3440_k_connected_longest_cycle_length_gt G k (by omega) hG C hC hCmax
  have h2 := op3440_longest_cycle_length_le_longest_path_length_add_one G P hPmax C hC
  have h := op3440_fixed_path_cycle_separator_bound G k (by omega) hG P hP (hPmax u v)
    (by omega) C hC hCmax
  dsimp only at h ⊢
  generalize {x : V | x ∈ P.support ∧ x ∈ C.support}.ncard = t at h ⊢
  have ht : 3 ≤ t := by
    by_contra! he
    rw [Nat.sub_eq_zero_of_le (show t ≤ 3 by omega),mul_zero] at h
    omega
  obtain ⟨r,hr⟩ := Nat.exists_eq_add_of_le ht
  subst t
  rw [show 3+r-1 = r+2 by omega,show 3+r-2 = r+1 by omega,show 3+r-3 = r by omega] at h
  nlinarith
