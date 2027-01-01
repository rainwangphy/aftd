import AFTD.Prelude
import AFTD.Kb.GameTheoryEconomics.RankPairSurplusZero
import AFTD.Kb.GameTheoryEconomics.RankPairSubsetTransfer

/-!
# rank_pair_small_recipient

Topic: social_choice   Node: f63f9807c098

Provenance: helper lemma. OP-3476, arXiv:2612.15764 §10, Conjecture 1 and Proposition 2, https://arxiv.org/pdf/2612.15764#page=17. Transfer to a prescribed small sum via a surplus owner of rank zero.

Suppose a list of natural numbers increased by one in some row is the sum of two permutations of zero through n−1. The increase may instead be assigned to any specified row of original sum at most one.
-/

open Finset

theorem rank_pair_small_recipient (n : ℕ) (T : Fin n → ℕ)
    (h : ∃ (A B : Equiv.Perm (Fin n)) (x : Fin n),
      ∀ i, (A i).val + (B i).val = T i + if i = x then 1 else 0)
    (y : Fin n) (small : T y ≤ 1) :
    ∃ C D : Equiv.Perm (Fin n), ∀ i,
      (C i).val + (D i).val = T i + if i = y then 1 else 0 := by
  obtain ⟨A,B,x,zero,hx⟩ := rank_pair_surplus_zero n T h
  by_cases e : y = x
  · exact ⟨A,B,e.symm ▸ hx⟩
  have ay := A.injective.ne e
  have s := hx y
  rw [if_neg e] at s
  have byz : (B y).val = 0 := by omega
  let U := ({A x} : Finset (Fin n))
  obtain ⟨C,D,j⟩ := rank_pair_subset_transfer n B A U
  refine ⟨C,D,fun i => ?_⟩
  have b : A x = B y := Fin.ext (zero.trans byz.symm)
  have a : A i ∈ U ↔ i = x := by simp [U,A.injective.eq_iff]
  have c : B i ∈ U ↔ i = y := by simp [U,b,B.injective.eq_iff]
  have f := j i
  simp only [a,c] at f
  have := hx i
  omega
