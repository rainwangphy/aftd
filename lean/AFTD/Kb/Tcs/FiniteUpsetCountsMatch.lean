import AFTD.Prelude
import AFTD.Kb.GameTheoryEconomics.TotalPreorder
import AFTD.Kb.GameTheoryEconomics.LinearOrderToTotalPreorder

/-!
# finite_upset_counts_match

Topic: graphs   Node: a8aac6ca1a28

Provenance: helper lemma. Helper for OP-4714, arXiv:2612.45069 §1. Transfer from odd labels to initial labels by divisibility.

For a finite index type ι and partial order α, let d and c map ι to α. If for every upward closed predicate U the number of indices satisfying U on d is at most the corresponding number on c, there is a permutation e of ι with d i ≤ c (e i) for every i.
-/

open Classical in
theorem finite_upset_counts_match {ι α : Type*} [Fintype ι] [PartialOrder α]
    (d c : ι → α)
    (h : ∀ U : α → Prop, Monotone U →
      (Finset.univ.filter fun i => U (d i)).card ≤
      (Finset.univ.filter fun i => U (c i)).card) :
    ∃ e : Equiv.Perm ι, ∀ i, d i ≤ c (e i) := by
  classical
  let N := fun i => Finset.univ.filter fun j => d i ≤ c j
  have hall : ∀ S : Finset ι, S.card ≤ (S.biUnion N).card := by
    intro S
    let U := fun x => ∃ i ∈ S, d i ≤ x
    have hU (x : α) : U x ↔ ∃ i ∈ S, d i ≤ x := Iff.rfl
    have hmono : Monotone U := by
      rintro x y hxy ⟨i, hi, hx⟩
      exact ⟨i, hi, hx.trans hxy⟩
    clear_value U
    refine le_trans ?_ ((h U hmono).trans ?_)
    · apply Finset.card_le_card
      intro i hi
      exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, (hU _).mpr ⟨i, hi, le_rfl⟩⟩
    · apply Finset.card_le_card
      intro j hj
      obtain ⟨i, hi, hij⟩ := (hU _).mp (Finset.mem_filter.mp hj).2
      exact Finset.mem_biUnion.mpr ⟨i, hi, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hij⟩⟩
  obtain ⟨f, hf, hm⟩ := (Finset.all_card_le_biUnion_card_iff_exists_injective N).mp hall
  exact ⟨Equiv.ofBijective f ⟨hf, Finite.surjective_of_injective hf⟩,
    fun i => (Finset.mem_filter.mp (hm i)).2⟩
