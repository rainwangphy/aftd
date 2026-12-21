import AFTD.Prelude
import AFTD.Kb.GameTheoryEconomics.EpmmsTwoExceptionsStrictHall

/-!
# epmms_tight_family_residual

Topic: fair_division   Node: b5a09e486504

Provenance: helper lemma. Helper for OP-3130, arXiv:2612.06515, Section 6. Compare arXiv:2612.28336, Sections 2–4.

Freeze a largest family of regular bundles contained in a candidate that satisfies Hall and has exactly as many acceptors as bundles. Every disjoint nonempty collection of regular bundles in any candidate extending this family has strictly more outside acceptors than bundles.
-/

set_option maxHeartbeats 2000000
open Finset E3130
namespace E3130
variable {I B : Type} [DecidableEq I] [DecidableEq B]
def residual (d : B → Finset I) (F : Finset B) (b : B) := d b \ nb d F
lemma res_nb (d : B → Finset I) (F T : Finset B) :
    nb (residual d F) T = nb d T \ nb d F := by
  ext i
  simp only [nb,residual,mem_biUnion,mem_sdiff]
  grind
lemma append_hall {d : B → Finset I} {F P : Finset B}
    (h : halls d F) (g : halls (residual d F) P) : halls d (F ∪ P) := by
  intro S hs
  have hf := h (S ∩ F) inter_subset_right
  have hp := g (S \ F) (by
    intro x hx
    exact (mem_union.mp (hs (mem_sdiff.mp hx).1)).resolve_left (mem_sdiff.mp hx).2)
  have sub : nb d (S ∩ F) ∪ nb (residual d F) (S \ F) ⊆ nb d S := by
    rw [res_nb]
    exact union_subset (E3130.mono d inter_subset_left)
      (sdiff_subset.trans (E3130.mono d sdiff_subset))
  have dis : Disjoint (nb d (S ∩ F)) (nb (residual d F) (S \ F)) := by
    rw [res_nb]
    exact disjoint_sdiff.mono_left (E3130.mono d inter_subset_right)
  have hc := card_le_card sub
  rw [card_union_of_disjoint dis] at hc
  have := card_sdiff_add_card_inter S F
  omega
end E3130

theorem epmms_tight_family_residual {I B : Type} [DecidableEq I] [DecidableEq B] [Fintype B]
    (d : B → Finset I) (C : Finset (Finset B)) (R F : Finset B)
    (hr : F ⊆ R) (hf : halls d F) (hc : (nb d F).card = F.card)
    (maxF : ∀ T ⊆ R, halls d T → (nb d T).card = T.card →
      (∃ P ∈ C, T ⊆ P) → T.card ≤ F.card)
    (P : Finset B) (hP : P ∈ C) (fP : F ⊆ P)
    (ha : ∀ b ∈ P \ F, (residual d F b).Nonempty) :
    ∀ T ⊆ P \ F, T ⊆ R → T.Nonempty → T.card < (nb (residual d F) T).card := by
  classical
  intro T sub tr ne
  by_contra! h
  let E := T.powerset.filter fun S => S.Nonempty ∧ (nb (residual d F) S).card ≤ S.card
  have he : T ∈ E := mem_filter.mpr ⟨mem_powerset.mpr (Subset.refl _),ne,h⟩
  obtain ⟨S,hs,least⟩ := exists_min_image E Finset.card ⟨T,he⟩
  obtain ⟨st,sn,small⟩ := mem_filter.mp hs
  have ss := mem_powerset.mp st
  have strict (U) (us : U ⊂ S) (un : U.Nonempty) : U.card < (nb (residual d F) U).card := by
    by_contra! fail
    exact (card_lt_card us).not_ge (least U (mem_filter.mpr
      ⟨mem_powerset.mpr (us.1.trans ss),un,fail⟩))
  have eq : (nb (residual d F) S).card = S.card := by
    obtain ⟨b,hb⟩ := sn
    rcases (S.erase b).eq_empty_or_nonempty with e|pos
    · have a : (nb (residual d F) S).Nonempty := (ha b (sub (ss hb))).mono (incl hb)
      have k := card_pos.mpr a
      have l := card_erase_add_one hb
      rw [e,card_empty] at l
      omega
    have k := strict _ (erase_ssubset hb) pos
    have l := card_le_card (E3130.mono (residual d F) (erase_subset b S))
    have m := card_erase_add_one hb
    omega
  have high : halls (residual d F) S := by
    intro U us
    rcases eq_or_ssubset_of_subset us with rfl|lt
    · exact eq.ge
    rcases U.eq_empty_or_nonempty with e|pos
    · simp [e]
    exact (strict U lt pos).le
  have dis : Disjoint F S := disjoint_sdiff.mono_right (ss.trans sub)
  have cnt : (nb d (F ∪ S)).card = (F ∪ S).card := by
    rw [nb_union,union_comm,← card_sdiff_add_card,card_union_of_disjoint dis,← res_nb,eq,hc,add_comm]
  have large := maxF (F ∪ S) (union_subset hr (ss.trans tr)) (append_hall hf high) cnt
    ⟨P,hP,union_subset fP (ss.trans (sub.trans sdiff_subset))⟩
  rw [card_union_of_disjoint dis] at large
  have k := card_pos.mpr sn
  omega
