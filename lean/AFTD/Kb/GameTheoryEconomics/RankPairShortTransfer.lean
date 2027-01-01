import AFTD.Prelude
import AFTD.Kb.GameTheoryEconomics.RankPairSmallRecipient

/-!
# rank_pair_short_transfer

Topic: social_choice   Node: 8195056f13c2

Provenance: helper lemma. OP-3476, arXiv:2612.15764 §10, Conjecture 1 and Proposition 2, https://arxiv.org/pdf/2612.15764#page=17. Symmetric short transfer for either endpoint.

For two rank permutations A and B and distinct rows x,y, one can subtract one from the sum at x and add one at y, obtaining the sum of two permutations, whenever the original sum at y is at most one or the original sum at x is within one of twice the largest rank.
-/

namespace ShortRankTransfer

private lemma toSmall (n : ℕ) (A B : Equiv.Perm (Fin n)) (x y : Fin n) (xy : x ≠ y)
    (small : (A y).val + (B y).val ≤ 1) :
    ∃ C D : Equiv.Perm (Fin n), ∀ i,
      (C i).val + (D i).val + (if i = x then 1 else 0) =
      (A i).val + (B i).val + (if i = y then 1 else 0) := by
  let T (i) := (A i).val + (B i).val - if i = x then 1 else 0
  have pos : 0 < (A x).val + (B x).val := by
    have := A.injective.ne xy
    have := B.injective.ne xy
    omega
  have old (i) : (A i).val + (B i).val = T i + if i = x then 1 else 0 := by
    unfold T
    split
    · subst i; omega
    omega
  obtain ⟨C,D,h⟩ := rank_pair_small_recipient n T ⟨A,B,x,old⟩ y (by unfold T; omega)
  exact ⟨C,D,fun i => by have := h i; have := old i; omega⟩

end ShortRankTransfer

theorem rank_pair_short_transfer (n : ℕ) (A B : Equiv.Perm (Fin n)) (x y : Fin n) (xy : x ≠ y)
    (edge : (A y).val + (B y).val ≤ 1 ∨ 2*(n-1) ≤ (A x).val + (B x).val + 1) :
    ∃ C D : Equiv.Perm (Fin n), ∀ i,
      (C i).val + (D i).val + (if i = x then 1 else 0) =
      (A i).val + (B i).val + (if i = y then 1 else 0) := by
  rcases edge with h|h
  · exact ShortRankTransfer.toSmall n A B x y xy h
  obtain ⟨C,D,p⟩ := ShortRankTransfer.toSmall n (A.trans Fin.revPerm) (B.trans Fin.revPerm)
    y x xy.symm (by simp only [Equiv.trans_apply,Fin.revPerm_apply,Fin.val_rev]; omega)
  refine ⟨C.trans Fin.revPerm,D.trans Fin.revPerm,fun i => ?_⟩
  have e := p i
  simp only [Equiv.trans_apply,Fin.revPerm_apply,Fin.val_rev] at e ⊢
  omega
