import AFTD.Prelude
import AFTD.Kb.Tcs.BalancedChainAffineAvoid

/-!
# balanced_chain_slice_exchange

Topic: combinatorics   Node: 1033b882f226

Provenance: helper lemma. Step towards balanced_chain_quadratic, OP-4444, on the size question in Section 7 of arXiv:2612.39219.

Fix a balanced signing of 2(q+1)p labels with prime p and 0 < q < p. Given fewer than p sets whose sizes rounded down after division by two are all nonzero modulo p, there is a balanced signing differing by at most p exchanges whose positive count on each set differs from that rounded half-size.
-/

open Finset in
theorem balanced_chain_slice_exchange {p q n : ℕ} [Fact p.Prime]
    (hq : 0 < q) (hp : q < p) (hn : n = 2*((q+1)*p))
    (T : Finset (Fin n)) (ht : T.card = (q+1)*p)
    (E : Finset (Finset (Fin n))) (he : E.card < p)
    (avoid : ∀ S ∈ E, ¬ p ∣ S.card/2) :
    ∃ Y : Finset (Fin n), Y.card = (q+1)*p ∧
      (T \ Y).card ≤ p ∧ (Y \ T).card ≤ p ∧ ∀ S ∈ E, (S ∩ Y).card ≠ S.card/2 := by
  classical
  let a := fun (S : Finset (Fin n)) (i : Fin n) => if i ∈ S then (1 : ZMod p) else 0
  let b := fun S : Finset (Fin n) => ((S.card/2 : ℕ) : ZMod p)
  have bn (S) (hs : S ∈ E) : b S ≠ 0 := by
    exact mt (ZMod.natCast_eq_zero_iff _ _).mp (avoid S hs)
  have one : ¬ p ∣ q.choose q := by
    rw [Nat.choose_self]
    exact Nat.not_dvd_of_pos_of_lt (by decide) (Fact.out : p.Prime).one_lt
  obtain ⟨A,at',ac,na⟩ := balanced_chain_affine_avoid hq one T ht E he a b bn
  let c := fun S => b S - ∑ i ∈ A, a S i
  have cn (S) (hs : S ∈ E) : c S ≠ 0 := sub_ne_zero.mpr (Ne.symm (na S hs))
  have tc : (Tᶜ).card = (q+1)*p := by rw [card_compl,Fintype.card_fin,ht,hn]; omega
  have next : ¬ p ∣ q.choose 1 := by rw [Nat.choose_one_right]; exact Nat.not_dvd_of_pos_of_lt hq hp
  obtain ⟨B,bt,bc,nb⟩ := balanced_chain_affine_avoid (by decide : 0 < 1) next Tᶜ tc E he a c cn
  rw [one_mul] at bc
  have dis : Disjoint A B := disjoint_left.mpr fun _ u v => mem_compl.mp (bt v) (at' u)
  refine ⟨A ∪ B,?_,?_,?_,?_⟩
  · rw [card_union_of_disjoint dis,ac,bc,add_mul,one_mul]
  · apply le_trans (card_le_card (show T \ (A ∪ B) ⊆ T \ A from
      sdiff_subset_sdiff (Subset.refl _) subset_union_left))
    rw [card_sdiff_of_subset at',ht,ac,add_mul,one_mul]
    omega
  · apply le_trans _ bc.le
    apply card_le_card
    intro i h
    obtain ⟨u,v⟩ := mem_sdiff.mp h
    exact (mem_union.mp u).resolve_left fun z => v (at' z)
  · intro S hs eq
    apply nb S hs
    have total : ∑ i ∈ A ∪ B, a S i = b S := by
      simp only [a,b,← sum_filter,sum_const,nsmul_eq_mul,mul_one]
      rw [show (A ∪ B).filter (fun i => i ∈ S) = S ∩ (A ∪ B) by ext; simp [and_comm],eq]
    rw [sum_union dis] at total
    exact eq_sub_of_add_eq (by rw [add_comm]; exact total)
