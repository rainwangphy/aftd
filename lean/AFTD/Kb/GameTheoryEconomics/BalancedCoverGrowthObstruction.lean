import AFTD.Prelude

/-!
# balanced_cover_growth_obstruction

Topic: fair_division   Node: 20e43249fd40

Provenance: helper lemma. IN-3369, OP-3985. Balanced Fair Division, arXiv:2612.29275 §7. Experiment 91845, last two sections of sweep.md. The one-row matching consisting of S has no unsafe extension. The inability to retain x refutes a cover-preserving strengthening of the proposed two-rank induction.

Take any eight-element type with decidable equality, a triple S and an element x of S. There are disjoint families H,L with S in neither and with no two disjoint triples in either. For any two disjoint triples A,B outside L covering x, one of A,B admits two distinct points outside both whose addition individually gives a four-set all of whose triples belong to H.
-/

open Finset
set_option maxHeartbeats 650000
namespace Cover3369
variable {α : Type} [DecidableEq α] [Fintype α]

lemma force {S R : Finset α} (len : Fintype.card α = 8)
    (sc : S.card = 3) (rc : R.card = 3) (dis : Disjoint S R) :
    ∃ d u : α, d ≠ u ∧ d ∉ S ∪ R ∧ u ∉ S ∪ R ∧
      (∀ T ⊆ insert d R, Disjoint T S) ∧ (∀ T ⊆ insert u R, Disjoint T S) := by
  obtain ⟨d,hd,u,hu,ne⟩ := one_lt_card.mp (show 1 < ((S ∪ R)ᶜ).card by
    rw [card_compl,len,card_union_of_disjoint dis,sc,rc]; decide)
  have safe (a) (ha : a ∈ (S ∪ R)ᶜ) : ∀ T ⊆ insert a R, Disjoint T S := by
    intro T sub
    exact (disjoint_insert_left.mpr
      ⟨fun h => mem_compl.mp ha (mem_union_left _ h),dis.symm⟩).mono_left sub
  exact ⟨d,u,ne,mem_compl.mp hd,mem_compl.mp hu,safe d hd,safe u hu⟩

end Cover3369

theorem balanced_cover_growth_obstruction {α : Type} [DecidableEq α] [Fintype α]
    (size : Fintype.card α = 8) (S : Finset α) (sz : S.card = 3) (x : α) (hx : x ∈ S) :
    ∃ H L : Finset α → Prop,
      (∀ T, H T → ¬ L T) ∧ ¬ H S ∧ ¬ L S ∧
      (∀ A B : Finset α, A.card = 3 → B.card = 3 → Disjoint A B →
        ¬ (H A ∧ H B) ∧ ¬ (L A ∧ L B)) ∧
      ∀ A B : Finset α, A.card = 3 → B.card = 3 → Disjoint A B →
        ¬ L A → ¬ L B → x ∈ A ∪ B →
        ∃ R ∈ ({A,B} : Finset (Finset α)), ∃ d u : α, d ≠ u ∧
          d ∉ A ∪ B ∧ u ∉ A ∪ B ∧
          (∀ T ⊆ insert d R, T.card = 3 → H T) ∧
          (∀ T ⊆ insert u R, T.card = 3 → H T) := by
  let H := fun T : Finset α => Disjoint T S
  let L := fun T : Finset α => x ∈ T ∧ T ≠ S
  refine ⟨H,L,fun T h a => disjoint_left.mp h a.1 hx,
    fun h => disjoint_left.mp h hx hx,fun h => h.2 rfl,?_,?_⟩
  · intro A B ca cb sep
    refine ⟨?_,fun h => disjoint_left.mp sep h.1.1 h.2.1⟩
    intro h
    have off := disjoint_union_left.mpr (show Disjoint A S ∧ Disjoint B S from h)
    have le := card_le_univ (A ∪ B ∪ S)
    rw [card_union_of_disjoint off,card_union_of_disjoint sep,ca,cb,sz,size] at le
    omega
  intro A B ca cb sep a b used
  rcases mem_union.mp used with h|h
  · have eq : A = S := Classical.byContradiction fun ne => a ⟨h,ne⟩
    subst A
    obtain ⟨d,u,ne,hd,hu,da,ua⟩ := Cover3369.force size sz cb sep
    exact ⟨B,by simp,d,u,ne,hd,hu,fun t s _ => da _ s,fun t s _ => ua _ s⟩
  · have eq : B = S := Classical.byContradiction fun ne => b ⟨h,ne⟩
    subst B
    obtain ⟨d,u,ne,hd,hu,da,ua⟩ := Cover3369.force size sz ca sep.symm
    rw [union_comm A S]
    exact ⟨A,by simp,d,u,ne,hd,hu,fun t s _ => da _ s,fun t s _ => ua _ s⟩
