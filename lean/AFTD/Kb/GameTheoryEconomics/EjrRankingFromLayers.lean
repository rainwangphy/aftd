import AFTD.Prelude
import AFTD.Kb.GameTheoryEconomics.EjrRankingFourSizes
import AFTD.Kb.GameTheoryEconomics.EjrRankingFromCores
import AFTD.Kb.GameTheoryEconomics.IsEjrCohesiveGroup
import AFTD.Kb.GameTheoryEconomics.IsEjrCommittee

/-!
# ejr_ranking_from_layers

Topic: social_choice   Node: a45b63486a2e

Provenance: original. Related work: IN-3681, OP-22. Compare arXiv:2007.01795 §7.1 Q2 and arXiv:2302.01989 Proposition 8. Experiments 96377 and 96433 tested the cycle and its neighbours. Use ejr_ranking_four_sizes on the unrestricted columns. The resulting guarantee permits arbitrary additional approvals on those columns, even when they split the old ballot types.

Let n, m, b, L be natural numbers, n and b positive. For an approval profile A on n voters and m candidates, let D be a candidate set of size from one to five, S any subset of the voters, and X a sequence of candidate sets indexed by all natural numbers. Assume X is monotone on all of ℕ, so X(r) is contained in X(s) whenever r ≤ s, even beyond L. For every r from zero through L assume that X(r) has at most r times b candidates and that each voter in S approves at least r of them. For each candidate c outside D assume that its supporter count times (|D|+b−1) is less than n, that its supporter count times (m−1) is less than (L+1)n, and that the number of supporters of c outside S times (m−1) is less than n. There exists a permutation σ of Fin m assigning positions, such that for every natural k from zero through m the candidates c with position σ(c) less than k form an EJR committee at size k for A.
-/

namespace EJRLayer
open Finset
variable {n m : ℕ}
abbrev USet (m : ℕ) := Finset (Fin m)

def voters (A : Fin n → USet m) (c : Fin m) := univ.filter fun i => c ∈ A i

lemma fit {d b g n k l : ℕ} (pd : 0 < d) (pl : 0 < l) (claim : l*n ≤ g*k)
    (rate : g*(d+b-1) < n) : d + l*b ≤ k := by
  by_contra! late
  have e : k ≤ l*(d+b-1) := by
    rw [← show d-1+b = d+b-1 by omega,mul_add]
    have t : 1*(d-1) ≤ l*(d-1) := Nat.mul_le_mul_right (d-1) pl
    rw [one_mul] at t
    omega
  have h := (Nat.mul_le_mul_left g e).trans_lt (by
    rw [mul_left_comm]
    exact Nat.mul_lt_mul_of_pos_left rate pl : g*(l*(d+b-1)) < l*n)
  exact h.not_ge claim

lemma early {A : Fin n → USet m} (hn : 0 < n) (D : USet m)
    (pd : 0 < D.card) (sd : D.card ≤ 5) :
    ∃ U : ℕ → USet m, Monotone U ∧ (∀ k, U k ⊆ D) ∧
    ∀ k < D.card, (U k).card ≤ k ∧
    ∀ l, 1 ≤ l → ∀ G : USet n, l*n ≤ G.card*k →
      l ≤ (D.filter fun c => ∀ i ∈ G, c ∈ A i).card →
      ∃ i ∈ G, l ≤ (A i ∩ U k).card := by
  by_cases base : D.card = 1
  · refine ⟨fun _ => ∅,monotone_const,fun _ => empty_subset _,fun k hk => ⟨by simp,?_⟩⟩
    intro l pl G due
    rw [show k = 0 by omega,mul_zero] at due
    exact False.elim ((Nat.mul_pos pl hn).not_ge due)
  have dm := card_le_univ D
  rw [Fintype.card_fin] at dm
  let B := fun i => A i ∩ D
  obtain ⟨π,ok⟩ := ejr_ranking_four_sizes (a:=1) (t:=D.card-1) B hn
    (by omega) (by omega) (by omega)
  let W (k : ℕ) := univ.filter fun c => (π c).val < k
  refine ⟨fun k => D ∩ W k,?_,fun _ => inter_subset_left,?_⟩
  · intro j k h c hc
    obtain ⟨cd,cw⟩ := mem_inter.mp hc
    exact mem_inter.mpr ⟨cd,mem_filter.mpr ⟨mem_univ _,((mem_filter.mp cw).2.trans_le h)⟩⟩
  intro k hk
  by_cases pk : 1 ≤ k
  · have e := ok k pk (by omega)
    refine ⟨(card_le_card inter_subset_right).trans e.1.le,?_⟩
    intro l pl G due many
    have h : is_ejr_cohesive_group B k l G := by
      refine ⟨due,many.trans (card_le_card ?_)⟩
      intro c hc
      obtain ⟨cd,all⟩ := mem_filter.mp hc
      exact mem_filter.mpr ⟨mem_univ _,fun i gi => mem_inter.mpr ⟨all i gi,cd⟩⟩
    obtain ⟨i,gi,w⟩ := e.2 l pl G h
    exact ⟨i,gi,by rw [← inter_assoc]; exact w⟩
  have kz : k = 0 := by omega
  refine ⟨by simp [W,kz],?_⟩
  intro l pl G due
  rw [kz,mul_zero] at due
  exact False.elim ((Nat.mul_pos pl hn).not_ge due)

end EJRLayer

open EJRLayer Finset

theorem ejr_ranking_from_layers {n m b L : ℕ} (A : Fin n → USet m)
    (D : USet m) (S : USet n) (X : ℕ → USet m) (hn : 0 < n)
    (pd : 0 < D.card) (sd : D.card ≤ 5) (pb : 0 < b)
    (mx : Monotone X) (layers : ∀ r ≤ L, (X r).card ≤ r*b ∧ ∀ i ∈ S, r ≤ (A i ∩ X r).card)
    (small : ∀ c ∉ D, (voters A c).card*(D.card+b-1) < n ∧
      (voters A c).card*(m-1) < (L+1)*n ∧ ((voters A c) \ S).card*(m-1) < n) :
    ∃ σ : Equiv.Perm (Fin m), ∀ k, k ≤ m →
      is_ejr_committee A k (univ.filter fun c => (σ c).val < k) := by
  obtain ⟨U,mu,uD,u⟩ := early (A:=A) hn D pd sd
  let r (k : ℕ) := min L ((k-D.card)/b)
  have mr : Monotone r := fun _ _ h =>
    min_le_min_left _ (Nat.div_le_div_right (Nat.sub_le_sub_right h _))
  let V (k : ℕ) := if k < D.card then U k else D ∪ X (r k)
  have mv : Monotone V := by
    intro j k h
    dsimp [V]
    split_ifs with a z z
    · exact mu h
    · exact (uD j).trans subset_union_left
    · omega
    · exact union_subset_union (Subset.rfl) (mx (mr h))
  let P (k : ℕ) : USet m := if m ≤ k then univ else V k
  have mp : Monotone P := by
    intro j k h
    dsimp [P]
    split_ifs with a z z <;> first | exact subset_univ _ | exact mv h | omega
  have cost (k : ℕ) (km : k ≤ m) : (P k).card ≤ k := by
    dsimp [P,V]
    split_ifs with a z
    · simpa using a
    · exact (u k z).1
    apply (card_union_le _ _).trans
    have x := (layers (r k) (min_le_left _ _)).1
    have le : r k * b ≤ k-D.card :=
      (Nat.le_div_iff_mul_le pb).mp (min_le_right _ _)
    omega
  suffices sat : ∀ k, k ≤ m → True → ∀ l, 1 ≤ l → ∀ G : USet n,
      is_ejr_cohesive_group A k l G → ∃ i ∈ G, l ≤ (A i ∩ P k).card by
    simpa using ejr_ranking_from_cores A (fun _ => True) P mp cost sat
  intro k km _ l pl G claim
  obtain ⟨due,many⟩ := claim
  have pg : 0 < G.card := Nat.pos_of_mul_pos_right ((Nat.mul_pos pl hn).trans_le due)
  by_cases done : m ≤ k
  · obtain ⟨i,gi⟩ := card_pos.mp pg
    refine ⟨i,gi,many.trans (card_le_card ?_)⟩
    intro c hc
    exact mem_inter.mpr ⟨(mem_filter.mp hc).2 i gi,by simp [P,done]⟩
  have kl : k ≤ m-1 := by omega
  dsimp [P]
  rw [if_neg done]
  by_cases inside : ∀ c, (∀ i ∈ G, c ∈ A i) → c ∈ D
  · have q : l ≤ (D.filter fun c => ∀ i ∈ G, c ∈ A i).card := by
      refine many.trans (card_le_card ?_)
      intro c hc
      exact mem_filter.mpr ⟨inside c (mem_filter.mp hc).2,(mem_filter.mp hc).2⟩
    dsimp [V]
    split_ifs with h
    · exact (u k h).2 l pl G due q
    obtain ⟨i,gi⟩ := card_pos.mp pg
    refine ⟨i,gi,q.trans (card_le_card ?_)⟩
    intro c hc
    exact mem_inter.mpr ⟨(mem_filter.mp hc).2 i gi,mem_union_left _ (mem_filter.mp hc).1⟩
  push Not at inside
  obtain ⟨c,app,cd⟩ := inside
  have sub : G ⊆ voters A c := fun i gi => mem_filter.mpr ⟨mem_univ _,app i gi⟩
  obtain ⟨rate,top,out⟩ := small c cd
  have fitK := fit pd pl due ((Nat.mul_le_mul_right _ (card_le_card sub)).trans_lt rate)
  have cap : l ≤ L := by
    have lt := (due.trans (Nat.mul_le_mul (card_le_card sub) kl)).trans_lt top
    exact Nat.le_of_lt_succ (lt_of_mul_lt_mul_right lt (Nat.zero_le _))
  have use : l ≤ r k := le_min cap ((Nat.le_div_iff_mul_le pb).mpr (by omega))
  obtain ⟨i,gi,si⟩ : ∃ i ∈ G, i ∈ S := by
    by_contra! no
    have gs : G ⊆ voters A c \ S := fun i h => mem_sdiff.mpr ⟨sub h,no i h⟩
    have lo := (Nat.mul_le_mul_right n pl).trans (due.trans (Nat.mul_le_mul (card_le_card gs) kl))
    rw [one_mul] at lo
    exact out.not_ge lo
  dsimp [V]
  rw [if_neg (by omega : ¬ k < D.card)]
  exact ⟨i,gi,(use.trans ((layers (r k) (min_le_left _ _)).2 i si)).trans
    (card_le_card (inter_subset_inter_left subset_union_right))⟩
