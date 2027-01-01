import AFTD.Prelude
import AFTD.Kb.GameTheoryEconomics.UnitTripleScoreTransfer

/-!
# unit_rank_transfer_many

Topic: social_choice   Node: ce8958a2b83c

Provenance: helper lemma. OP-3476, arXiv:2612.15764 §10, Conjecture 1, https://arxiv.org/pdf/2612.15764#page=17. Extend the triple exchange by holding extra permutations fixed.

For k at least three and any k permutations P on Fin n, if their rank sum at y is smaller than at x, then k permutations Q on Fin n realize the same sums except for one unit transferred from x to y.
-/

theorem unit_rank_transfer_many (n k : ℕ) (hk : 3 ≤ k)
    (P : Fin k → Equiv.Perm (Fin n)) (x y : Fin n)
    (h : (∑ v, (P v y).val) < (∑ v, (P v x).val)) :
    ∃ Q : Fin k → Equiv.Perm (Fin n), ∀ i,
      (∑ v, (Q v i).val) + (if i = x then 1 else 0) =
      (∑ v, (P v i).val) + (if i = y then 1 else 0) := by
  induction k, hk using Nat.le_induction with
  | base => exact unit_triple_score_transfer n P x y h
  | succ k hk ih =>
    have pick : ∃ v : Fin (k+1), (P v x).val ≤ (P v y).val ∨
        ∀ j, (P j y).val < (P j x).val := by
      by_cases e : ∃ v, (P v x).val ≤ (P v y).val
      · obtain ⟨v,le⟩ := e
        exact ⟨v,Or.inl le⟩
      exact ⟨0,Or.inr (fun j => lt_of_not_ge (fun hj => e ⟨j,hj⟩))⟩
    obtain ⟨v,hv⟩ := pick
    let p := Equiv.swap (0 : Fin (k+1)) v
    let R (j : Fin k) := P (p j.succ)
    have parts (i) : ∑ j, (P j i).val = (P v i).val + ∑ j, (R j i).val := by
      rw [← Equiv.sum_comp p (fun j => (P j i).val),Fin.sum_univ_succ]
      simp [p,R]
    have lt : (∑ j, (R j y).val) < ∑ j, (R j x).val := by
      rcases hv with hv|hv
      · rw [parts,parts] at h
        omega
      exact Finset.sum_lt_sum (fun j _ => (hv (p j.succ)).le)
        ⟨⟨0,by omega⟩,Finset.mem_univ _,hv _⟩
    obtain ⟨Q,hQ⟩ := ih R lt
    refine ⟨Fin.cons (P v) Q,fun i => ?_⟩
    rw [parts i,Fin.sum_univ_succ]
    simp only [Fin.cons_zero,Fin.cons_succ]
    have := hQ i
    omega
