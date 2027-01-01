import AFTD.Prelude
import AFTD.Kb.GameTheoryEconomics.EjrUnitSizeMap
import AFTD.Kb.GameTheoryEconomics.IsEjrCommittee
import AFTD.Kb.GameTheoryEconomics.IsEjrCohesiveGroup

/-!
# ejr_one_new_member

Topic: social_choice   Node: 19805985f677

Provenance: original. Related work: OP-22, IN-3737. All-prefix approval rankings, arXiv:2007.01795 §7.1 Question 2. Compare the single-size theorem in arXiv:1407.8269 Theorem 10, the fixed-size reconfiguration problem in arXiv:2504.15157 and the open ranking question in arXiv:2612.35194. Experiments 98103 and 98105, tool ejr_size_frontier. See state/campaigns/ejr_committee_monotone_chain_exists/maps.md.

For every approval profile with at least one voter there is a finite sequence from the empty to the full committee such that each transition introduces at most one new candidate and its resulting committee satisfies EJR at its own cardinality. There is no bound on simultaneous removals, and a removed candidate may return.
-/

namespace EJRSizeMap
open Finset

lemma overlap_clock {m : ℕ} (R : Finset (Fin m) → Prop) (h₀ : R ∅) (htop : ¬ R univ) :
    ∃ t : Finset (Fin m) → ℕ, Monotone t ∧ (∀ W, t W ≤ m) ∧
      (∀ W c, t (insert c W) ≤ t W + 1) ∧
      ∀ W, W.card = t W → ¬ R W ∧ ∃ U, R U ∧ (W \ U).card ≤ 1 := by
  classical
  let S : Finset (Finset (Fin m)) := univ.filter R
  have hs : S.Nonempty := ⟨∅, mem_filter.mpr ⟨mem_univ _, h₀⟩⟩
  have best (W : Finset (Fin m)) :
      ∃ U, R U ∧ ∀ Z, R Z → (W ∩ Z).card ≤ (W ∩ U).card := by
    obtain ⟨U, hu, hmax⟩ := exists_max_image S (fun U => (W ∩ U).card) hs
    exact ⟨U, (mem_filter.mp hu).2, fun Z hz => hmax Z (mem_filter.mpr ⟨mem_univ _, hz⟩)⟩
  choose f hf hmax using best
  refine ⟨fun W => (W ∩ f W).card + 1, ?_, ?_, ?_, ?_⟩
  · intro U W h
    apply Nat.add_le_add_right
    refine le_trans (card_le_card ?_) (hmax W (f U) (hf U))
    intro x hx
    exact mem_inter.mpr ⟨h (mem_inter.mp hx).1, (mem_inter.mp hx).2⟩
  · intro W
    have lt : (f W).card < m := by
      by_contra! h
      have he : f W = univ := eq_of_subset_of_card_le (subset_univ _) (by simpa using h)
      exact htop (he ▸ hf W)
    exact Nat.succ_le_of_lt (lt_of_le_of_lt (card_le_card Finset.inter_subset_right) lt)
  · intro W c
    let U := f (insert c W)
    have hsub : insert c W ∩ U ⊆ insert c (W ∩ U) := by
      intro x hx
      obtain ⟨h, hU⟩ := mem_inter.mp hx
      rcases mem_insert.mp h with he | hw
      · exact mem_insert.mpr (.inl he)
      · exact mem_insert.mpr (.inr (mem_inter.mpr ⟨hw, hU⟩))
    have hh := (card_le_card hsub).trans (card_insert_le c (W ∩ U))
    exact Nat.add_le_add_right (hh.trans (Nat.add_le_add_right (hmax W U (hf _)) 1)) 1
  · intro W he
    change W.card = (W ∩ f W).card + 1 at he
    constructor
    · intro hw
      have h := hmax W W hw
      rw [inter_self] at h
      omega
    · refine ⟨f W, hf W, ?_⟩
      have h := card_sdiff_add_card_inter W (f W)
      omega

end EJRSizeMap

theorem ejr_one_new_member {n m : ℕ} (A : Fin n → Finset (Fin m)) (hn : 0 < n) :
    Relation.ReflTransGen (fun U V : Finset (Fin m) =>
      (V \ U).card ≤ 1 ∧ is_ejr_committee A V.card V) ∅ Finset.univ := by
  classical
  let R := Relation.ReflTransGen (fun U V : Finset (Fin m) =>
    (V \ U).card ≤ 1 ∧ is_ejr_committee A V.card V) ∅
  by_contra htop
  obtain ⟨t, ht, cap, unit, fixed⟩ :=
    EJRSizeMap.overlap_clock R Relation.ReflTransGen.refl htop
  obtain ⟨W, hw⟩ := ejr_unit_size_map A hn t ht cap unit
  obtain ⟨hout, U, hu, hnew⟩ := fixed W hw.1
  have he : is_ejr_committee A W.card W := by rw [hw.1]; exact hw
  exact hout (Relation.ReflTransGen.tail hu ⟨hnew, he⟩)
