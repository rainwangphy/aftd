import AFTD.Prelude

/-!
# condorcet_rank_sparse_window

Topic: social_choice   Node: 99c827cba0ca

Provenance: helper lemma. OP-4157, IN-2563. Ordered response and rank tail reduction motivated by the acyclic cover formulation of Condorcet opposition. Related election question in https://hexagonmath.org/pdf/2611.00898v1. This lemma provides no election unconditionally.

One of K disjoint ordered integer intervals contains at most a 1/K proportion of an arbitrary finite score column.
-/

open Finset
set_option maxHeartbeats 2000000

theorem condorcet_rank_sparse_window
    {V : Type} [Fintype V] (s : V → ℕ) (K : ℕ) (hk : 0 < K)
    (lo hi : Fin K → ℕ) (hd : ∀ i j, i < j → hi i < lo j) :
    ∃ i, K * (Finset.univ.filter (fun v => lo i ≤ s v ∧ s v ≤ hi i)).card ≤
      Fintype.card V := by
  classical
  let F (i : Fin K) := univ.filter (fun v => lo i ≤ s v ∧ s v ≤ hi i)
  have pair : Set.PairwiseDisjoint (↑(univ : Finset (Fin K))) F := by
    intro i _ j _ h
    refine disjoint_left.mpr fun v h1 h2 => ?_
    have a := (mem_filter.mp h1).2
    have b := (mem_filter.mp h2).2
    rcases lt_or_gt_of_ne h with h|h
    · have := hd i j h
      omega
    have := hd j i h
    omega
  have bound := card_le_univ (univ.biUnion F)
  rw [card_biUnion pair] at bound
  by_contra! bad
  have gt : (∑ _i : Fin K, Fintype.card V) < ∑ i, K*(F i).card :=
    sum_lt_sum_of_nonempty (Finset.univ_nonempty_iff.mpr ⟨⟨0,hk⟩⟩) fun i _ => bad i
  rw [← Finset.mul_sum, sum_const,card_fin,smul_eq_mul] at gt
  exact not_lt_of_ge (Nat.mul_le_mul_left K bound) gt
