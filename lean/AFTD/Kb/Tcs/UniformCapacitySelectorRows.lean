import AFTD.Prelude
import AFTD.Kb.Tcs.UniformCapacitySelectorWeight

/-!
# uniform_capacity_selector_rows

Topic: online_algorithms   Node: 6748dbfaa9e9

Provenance: helper lemma. OP-3053, proposed here following arXiv:2612.01408 and arXiv:2406.15876. The general large-capacity limit with unknown t-wise activation law is not stated in those papers.

The uniform truncation table has nonnegative entries, unit mass in every row, and only returns feasible active subsets.
-/

open Finset

theorem uniform_capacity_selector_rows {V : Type*} [Fintype V] [DecidableEq V] (k : ℕ) :
    (∀ R S : Finset V, 0≤ uniform_capacity_selector_weight k R S) ∧
    (∀ R : Finset V, (∑ S,uniform_capacity_selector_weight k R S)=1) ∧
    (∀ R S : Finset V, ¬(S⊆R ∧ S.card≤ k) → uniform_capacity_selector_weight k R S=0) := by
  classical
  refine ⟨?_,?_,?_⟩
  · intro R S; unfold uniform_capacity_selector_weight; split_ifs <;> positivity
  · intro R
    let j := min k R.card
    have hpos : 0<(R.card.choose j:ℝ) := by exact_mod_cast Nat.choose_pos (min_le_right k R.card)
    change (∑ S : Finset V, if S∈R.powersetCard j then 1/(R.card.choose j:ℝ) else 0)=1
    rw [← sum_filter]
    have same : univ.filter (fun S : Finset V => S∈R.powersetCard j)=R.powersetCard j := by
      ext S; simp only [mem_filter,mem_univ,true_and]
    rw [same,sum_const,nsmul_eq_mul,card_powersetCard]
    field_simp
  · intro R S h
    apply if_neg
    intro hs
    obtain ⟨hsub,he⟩ := mem_powersetCard.mp hs
    exact h ⟨hsub,he.trans_le (min_le_left _ _)⟩
