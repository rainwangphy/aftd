import AFTD.Prelude
import AFTD.Kb.GameTheoryEconomics.BalancedTripleTwoRanksObstruction

/-!
# balanced_triple_trade_obstruction

Topic: fair_division   Node: 32c47fbb4a0f

Provenance: helper lemma. IN-3518, OP-3985. Balanced Fair Division, arXiv:2612.29275 §7. Experiments 93011 and 93015 from IN-3445, transfer3445.md. In particular on three disjoint four-sets mark one point and take threshold one, k equal to four and M the mixed shape predicate. Every trade using at least two disjoint mixed triples has a forbidden row, but a perfect forbidden matching is impossible.

Let M be any predicate on finite sets of a finite type and let S be a set of marked points. Suppose there are fewer than k times the truncated difference 4 minus t unmarked points. There is a forbidden family L of M triples with matching number below k. For every h, any h disjoint M triples supported on a set with fewer than ht marked points include a forbidden triple.
-/

open Finset

theorem balanced_triple_trade_obstruction {α : Type} [Fintype α] [DecidableEq α]
    (M : Finset α → Prop) (S : Finset α) (k t : ℕ)
    (small : Sᶜ.card < k * (4 - t)) :
    ∃ L : Finset α → Prop,
      (∀ e, L e → M e ∧ e.card = 3) ∧
      (∀ F : Fin k → Finset α, (∀ i j, i ≠ j → Disjoint (F i) (F j)) →
        ∃ i, ¬ L (F i)) ∧
      (∀ (h : ℕ) (R : Finset α), (R ∩ S).card < h * t →
        ∀ F : Fin h → Finset α, (∀ i, F i ⊆ R) →
        (∀ i, (F i).card = 3) → (∀ i, M (F i)) →
        (∀ i j, i ≠ j → Disjoint (F i) (F j)) → ∃ i, L (F i)) := by
  classical
  let L := fun e : Finset α => M e ∧ e.card = 3 ∧ (e ∩ S).card < t
  refine ⟨L, fun _ he => ⟨he.1, he.2.1⟩, ?_, ?_⟩
  · intro F sep
    by_contra! all
    apply (Nat.not_le_of_lt small)
    apply RankBarrier3369.count sep Sᶜ
    intro i
    obtain ⟨_, size, few⟩ := all i
    have eq := card_sdiff_add_card_inter (F i) S
    refine le_trans (show 4 - t ≤ (F i \ S).card by omega) (card_le_card ?_)
    intro x hx
    obtain ⟨mem,out⟩ := mem_sdiff.mp hx
    exact mem_inter.mpr ⟨mem,mem_compl.mpr out⟩
  · intro h R few F sub size cross sep
    by_contra! none
    apply (Nat.not_le_of_lt few)
    apply RankBarrier3369.count sep (R ∩ S)
    intro i
    have many : t ≤ (F i ∩ S).card :=
      Nat.le_of_not_gt (fun lt => none i ⟨cross i,size i,lt⟩)
    refine many.trans (card_le_card ?_)
    intro x hx
    obtain ⟨mem,mark⟩ := mem_inter.mp hx
    exact mem_inter.mpr ⟨mem,mem_inter.mpr ⟨sub i mem,mark⟩⟩
