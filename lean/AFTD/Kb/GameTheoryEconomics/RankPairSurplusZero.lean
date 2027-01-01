import AFTD.Prelude
import AFTD.Kb.GameTheoryEconomics.RankPairProtectedSurplus

/-!
# rank_pair_surplus_zero

Topic: social_choice   Node: 08bc71f67323

Provenance: helper lemma. OP-3476, arXiv:2612.15764 §10, Conjecture 1 and Proposition 2, https://arxiv.org/pdf/2612.15764#page=17. The case of an empty protected set.

If adding one at a single coordinate of a list T makes it the sum of two permutations of zero through n−1, then one can choose such a coordinate receiving rank zero in the first permutation.
-/

open Finset

theorem rank_pair_surplus_zero (n : ℕ) (T : Fin n → ℕ)
    (h : ∃ (A B : Equiv.Perm (Fin n)) (x : Fin n),
      ∀ i, (A i).val + (B i).val = T i + if i = x then 1 else 0) :
    ∃ (C D : Equiv.Perm (Fin n)) (y : Fin n), (C y).val = 0 ∧
      ∀ i, (C i).val + (D i).val = T i + if i = y then 1 else 0 := by
  obtain ⟨A,B,x,g⟩ := h
  obtain ⟨C,D,y,a,_,q⟩ := rank_pair_protected_surplus n T ∅ (fun _ => 0)
    ⟨A,B,x,by simp,g⟩
  exact ⟨C,D,y,a.resolve_left (Finset.notMem_empty _),q⟩
