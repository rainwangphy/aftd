import AFTD.Prelude
import AFTD.Kb.GameTheoryEconomics.IsEjrCommittee
import AFTD.Kb.GameTheoryEconomics.IsEjrCommitteeZero
import AFTD.Kb.GameTheoryEconomics.IsEjrCohesiveGroup

/-!
# ejr_two_step_size_map_iff

Topic: social_choice   Node: 86a91c43b0b4

Provenance: helper lemma. OP-22, IN-3737. All-prefix approval rankings, arXiv:2007.01795 §7.1 Question 2. Compare the single-size theorem in arXiv:1407.8269 Theorem 10, the fixed-size reconfiguration problem in arXiv:2504.15157 and the open ranking question in arXiv:2612.35194. Experiments 98103 and 98105, tool ejr_size_frontier. See state/campaigns/ejr_committee_monotone_chain_exists/maps.md.

For a profile A of approval ballots on m candidates, a size map assigns to each committee W a natural target t(W) at most m, monotonically under inclusion. A fixed EJR committee has exactly t(W) members and satisfies EJR at that size. Assume at least one voter. Every size map whose increase on inserting one candidate is at most two has a fixed EJR committee if and only if there is a finite path from the empty to the full committee by single insertions or single deletions (staying put is also allowed), with EJR at every resulting size.
-/

namespace EJRSizeMap
open Finset
variable {n m : ℕ}

def test (A : Fin n → Finset (Fin m)) (b : ℕ) : Prop :=
  ∀ t : Finset (Fin m) → ℕ, Monotone t → (∀ W, t W ≤ m) →
    (∀ W c, t (insert c W) ≤ t W + b) → ∃ W, is_ejr_committee A (t W) W

def move (A : Fin n → Finset (Fin m)) (U V : Finset (Fin m)) : Prop :=
  (∃ c, insert c U = V ∨ insert c V = U) ∧ is_ejr_committee A V.card V

lemma positive {A : Fin n → Finset (Fin m)} {t : Finset (Fin m) → ℕ} (ht : Monotone t)
    (step : ∀ W c, t (insert c W) ≤ t W + 2)
    (bad : ∀ W, ¬ is_ejr_committee A (t W) W) (hn : 0 < n)
    {W : Finset (Fin m)} (p : Relation.ReflTransGen (move A) ∅ W) : W.card < t W := by
  have away (V : Finset (Fin m)) (ok : is_ejr_committee A V.card V) : t V ≠ V.card :=
    fun eq => bad V (eq.symm ▸ ok)
  induction p with
  | refl =>
    have h := away ∅ (is_ejr_committee_zero A hn)
    rw [card_empty] at h ⊢
    omega
  | @tail U V _ h ih =>
    have nfix := away V h.2
    obtain ⟨c,e|e⟩ := h.1
    · subst V
      have inc := ht (subset_insert c U)
      have sz := card_insert_le c U
      omega
    · subst U
      by_cases hc : c ∈ V
      · rwa [insert_eq_of_mem hc] at ih
      rw [card_insert_of_notMem hc] at ih
      have inc := step V c
      omega
end EJRSizeMap
open EJRSizeMap Finset

theorem ejr_two_step_size_map_iff {n m : ℕ} (A : Fin n → Finset (Fin m)) (hn : 0 < n) :
    EJRSizeMap.test A 2 ↔ Relation.ReflTransGen (EJRSizeMap.move A) ∅ Finset.univ := by
  classical
  constructor
  · intro all
    by_contra no
    let R := Relation.ReflTransGen (move A) ∅
    let t (W : Finset (Fin m)) :=
      if R W then W.card + 1 else if is_ejr_committee A W.card W then W.card - 1 else W.card
    have cap (W) : t W ≤ m := by
      have h : W.card ≤ m := by simpa using card_le_univ W
      by_cases r : R W
      · have ne : W.card ≠ m := by
          intro e
          have eq : W = univ := eq_of_subset_of_card_le (subset_univ _) (by simp [e])
          exact no (eq ▸ r)
        simp only [t, if_pos r]
        omega
      · simp only [t, if_neg r]
        split <;> omega
    have inc (W : Finset (Fin m)) (c : Fin m) :
        t W ≤ t (insert c W) ∧ t (insert c W) ≤ t W + 2 := by
      by_cases hc : c ∈ W
      · simp [insert_eq_of_mem hc]
      have su : R W → is_ejr_committee A (insert c W).card (insert c W) → R (insert c W) :=
        fun r e => Relation.ReflTransGen.tail r ⟨⟨c,Or.inl rfl⟩,e⟩
      have dn : R (insert c W) → is_ejr_committee A W.card W → R W :=
        fun r e => Relation.ReflTransGen.tail r ⟨⟨c,Or.inr rfl⟩,e⟩
      have card := card_insert_of_notMem hc
      unfold t
      split_ifs <;> first | omega | exact False.elim (by solve_by_elim)
    have mono : Monotone t := by
      intro U V sub
      by_cases eq : V ⊆ U
      · rw [Subset.antisymm sub eq]
      obtain ⟨c,hc,s⟩ := ssubset_iff.mp (show U ⊂ V from ⟨sub,eq⟩)
      have h := (card_insert_of_notMem hc).symm.le.trans (card_le_card s)
      by_cases gap : V.card ≤ U.card + 1
      · have e := eq_of_subset_of_card_le s (gap.trans (card_insert_of_notMem hc).ge)
        exact (inc U c).1.trans (congrArg t e).le
      unfold t
      split_ifs <;> omega
    obtain ⟨W,h⟩ := all t mono cap (fun W c => (inc W c).2)
    have eq := h.1
    have ok : is_ejr_committee A W.card W := by rw [eq]; exact h
    by_cases hr : R W
    · simp [t,hr] at eq
    have nz : W.card ≠ 0 := fun e => hr ((card_eq_zero.mp e).symm ▸ Relation.ReflTransGen.refl)
    simp only [t,if_neg hr,if_pos ok] at eq
    omega
  · intro path t ht cap step
    by_contra! bad
    have h := EJRSizeMap.positive ht step bad hn path
    rw [card_univ,Fintype.card_fin] at h
    exact h.not_ge (cap _)
