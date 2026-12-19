import AFTD.Prelude

/-!
# maker_breaker_priority_set

Topic: combinatorial_games   Node: abc8a410ab57

Provenance: helper lemma. arXiv:2612.27130, Theorem 4.3 and Claim 4.4. Helper for the four-clique lower bound in the biased Maker–Breaker game.

For a finite vertex set A, natural priority d and budget b, one may choose at most b vertices from A whose total priority is at least b times the priority of every vertex left unchosen in A.
-/

open Finset in
theorem maker_breaker_priority_set {n : ℕ} (A : Finset (Fin n)) (d : Fin n → ℕ) (b : ℕ) :
    ∃ S ⊆ A, S.card ≤ b ∧ ∀ y ∈ A, y ∉ S → b * d y ≤ ∑ w ∈ S, d w := by
  induction b generalizing A with
  | zero => exact ⟨∅,empty_subset _,by simp,by simp⟩
  | succ b ih =>
    by_cases ha : A.Nonempty
    · obtain ⟨x,hx,hm⟩ := exists_max_image A d ha
      obtain ⟨S,hs,hb,hp⟩ := ih (A.erase x)
      have hxs : x ∉ S := fun h => notMem_erase _ _ (hs h)
      refine ⟨insert x S,insert_subset hx (hs.trans (erase_subset x A)),?_,?_⟩
      · rw [card_insert_of_notMem hxs]; omega
      intro y hy h
      have h1 : y ≠ x := fun e => h (mem_insert.mpr (Or.inl e))
      have h2 := hp y (mem_erase.mpr ⟨h1,hy⟩) (fun h' => h (mem_insert_of_mem h'))
      rw [Nat.succ_mul,sum_insert hxs,add_comm (d x)]
      exact Nat.add_le_add h2 (hm y hy)
    · rw [not_nonempty_iff_eq_empty.mp ha]
      exact ⟨∅,empty_subset _,by simp,by simp⟩
