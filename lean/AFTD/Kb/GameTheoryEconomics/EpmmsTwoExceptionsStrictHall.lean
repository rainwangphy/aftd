import AFTD.Prelude

/-!
# epmms_two_exceptions_strict_hall

Topic: fair_division   Node: 034ea8d7922f

Provenance: helper lemma. Helper for OP-3130, arXiv:2612.06515, Section 6. Compare arXiv:2612.28336, Sections 2–4.

Consider candidate partitions into as many bundles as agents, with nonempty sets of acceptors. At most two bundles in each partition are exceptional. Every nonempty collection of regular bundles has more acceptors than bundles. A divider rejecting a chosen collection of regular bundles in a partition with two exceptions can preserve these bundles and one exception and accept all the new bundles. Then some candidate satisfies Hall's condition.
-/

set_option maxHeartbeats 2000000
open Finset
namespace E3130
variable {I B : Type} [DecidableEq I] [DecidableEq B]
abbrev nb (d : B → Finset I) (S : Finset B) := S.biUnion d
def halls (d : B → Finset I) (P : Finset B) := ∀ T ⊆ P, T.card ≤ (nb d T).card
lemma mono (d : B → Finset I) {S T : Finset B} (h : S ⊆ T) : nb d S ⊆ nb d T := by
  intro i hi
  obtain ⟨b,hb,hi⟩ := mem_biUnion.mp hi
  exact mem_biUnion.mpr ⟨b,h hb,hi⟩
lemma incl {d : B → Finset I} {S : Finset B} {b : B} (h : b ∈ S) : d b ⊆ nb d S :=
  fun _ hi => mem_biUnion.mpr ⟨b,h,hi⟩
lemma nb_union (d : B → Finset I) (S T : Finset B) :
    nb d (S ∪ T) = nb d S ∪ nb d T := by simp [nb,union_biUnion]
end E3130
open E3130

theorem epmms_two_exceptions_strict_hall {I B : Type} [DecidableEq I] [DecidableEq B] [Fintype B]
    (A : Finset I) (R : Finset B) (d : B → Finset I) (C : Finset (Finset B))
    (start : C.Nonempty)
    (size : ∀ P ∈ C, P.card = A.card)
    (accept : ∀ P ∈ C, ∀ b ∈ P, (d b).Nonempty)
    (few : ∀ P ∈ C, (P \ R).card ≤ 2)
    (expand : ∀ P ∈ C, ∀ T ⊆ P, T ⊆ R → T.Nonempty → T.card < (nb d T).card)
    (cut : ∀ P ∈ C, (P \ R).card = 2 → ∀ S ⊆ P, S ⊆ R → ∀ i ∈ A, i ∉ nb d S →
      ∃ z ∈ P \ R, ∃ Q ∈ C, S ⊆ Q ∧ z ∈ Q ∧ ∀ b ∈ Q, b ∉ S → b ≠ z → i ∈ d b) :
    ∃ P ∈ C, halls d P := by
  classical
  by_contra bad
  have fail (P) (hP : P ∈ C) : ∃ T ⊆ P, (nb d T).card < T.card := by
    by_contra! h
    exact bad ⟨P,hP,h⟩
  have shape (P) (hP : P ∈ C) (T) (hT : T ⊆ P) (ht : (nb d T).card < T.card) :
      P \ R = T \ R ∧ (P \ R).card = 2 ∧ (nb d T).card + 1 = T.card := by
    have h1 : T \ R ⊆ P \ R := sdiff_subset_sdiff hT (Subset.refl R)
    have h2 := card_le_card h1
    have h3 := few P hP
    have h4 := card_sdiff_add_card_inter T R
    have h5 : (T ∩ R).card < (nb d T).card := by
      rcases (T ∩ R).eq_empty_or_nonempty with e|ne
      · have nt : T.Nonempty := card_pos.mp (by omega)
        obtain ⟨b,hb⟩ := nt
        rw [e,card_empty,card_pos]
        exact (accept P hP b (hT hb)).mono (incl hb)
      exact lt_of_lt_of_le (expand P hP _ (fun _ h => hT (mem_inter.mp h).1)
        inter_subset_right ne) (card_le_card (E3130.mono d inter_subset_left))
    exact ⟨(eq_of_subset_of_card_le h1 (by omega)).symm,by omega,by omega⟩
  let D := univ.filter fun T : Finset B => ∃ P ∈ C, T ⊆ P ∧ (nb d T).card < T.card
  have dn : D.Nonempty := by
    obtain ⟨P,hP⟩ := start
    obtain ⟨T,hT,ht⟩ := fail P hP
    exact ⟨T,mem_filter.mpr ⟨mem_univ _,P,hP,hT,ht⟩⟩
  obtain ⟨T,hD,maxT⟩ := exists_max_image D Finset.card dn
  obtain ⟨P,hP,hT,ht⟩ := (mem_filter.mp hD).2
  obtain ⟨eqP,twoP,ct⟩ := shape P hP T hT ht
  obtain ⟨i,hi,ni⟩ : ∃ i ∈ A, i ∉ nb d T := by
    by_contra! h
    have p := card_le_card (show A ⊆ nb d T from fun _ => h _)
    have q := card_le_card hT
    rw [size P hP] at q
    omega
  let S := T ∩ R
  have st : S ⊆ T := inter_subset_left
  have sr : S ⊆ R := inter_subset_right
  obtain ⟨z,hz,Q,hQ,sq,zq,new⟩ := cut P hP twoP S (st.trans hT) sr i hi
    (fun h => ni (E3130.mono d st h))
  obtain ⟨U,hu,ltu⟩ := fail Q hQ
  obtain ⟨eqQ,twoQ,cu⟩ := shape Q hQ U hu ltu
  have zt : z ∈ T := (mem_sdiff.mp (eqP ▸ hz : z ∈ T \ R)).1
  have nz := (mem_sdiff.mp hz).2
  have zu : z ∈ U := (mem_sdiff.mp (eqQ ▸ (mem_sdiff.mpr ⟨zq,nz⟩ : z ∈ Q \ R) :
      z ∈ U \ R)).1
  obtain ⟨b,hb,bz⟩ : ∃ b ∈ U \ R, b ≠ z := by
    by_contra! h
    have a := card_le_card (show U \ R ⊆ {z} from fun _ w => mem_singleton.mpr (h _ w))
    rw [← eqQ,card_singleton] at a
    omega
  have bu := (mem_sdiff.mp hb).1
  have ni' : i ∈ nb d U := incl bu (new b (hu bu)
    (fun h => (mem_sdiff.mp hb).2 (sr h)) bz)
  have overlap : (S ∩ U).card < (nb d T ∩ nb d U).card := by
    rcases (S ∩ U).eq_empty_or_nonempty with e|ne
    · obtain ⟨j,hj⟩ := accept Q hQ z zq
      rw [e,card_empty,card_pos]
      exact ⟨j,mem_inter.mpr ⟨incl zt hj,incl zu hj⟩⟩
    have sub : S ∩ U ⊆ S := inter_subset_left
    have w := expand P hP _ (sub.trans (st.trans hT)) (sub.trans sr) ne
    exact w.trans_le (card_le_card (subset_inter (E3130.mono d (sub.trans st))
      (E3130.mono d inter_subset_right)))
  have sCard : S.card + 2 = T.card := by
    have h := card_sdiff_add_card_inter T R
    rw [← eqP] at h
    unfold S
    omega
  have step : (nb d (S ∪ U)).card ≤ (nb d T ∪ nb d U).card :=
    card_le_card (by rw [nb_union]; exact union_subset_union (E3130.mono d st) (Subset.refl _))
  have v := card_union_add_card_inter (nb d T) (nb d U)
  have w := card_union_add_card_inter S U
  have ng : (nb d (S ∪ U)).card < (S ∪ U).card := by omega
  have mx := maxT (S ∪ U) (mem_filter.mpr ⟨mem_univ _,Q,hQ,union_subset sq hu,ng⟩)
  have grow : (nb d T).card < (nb d T ∪ nb d U).card :=
    card_lt_card ⟨subset_union_left,fun h => ni (h (mem_union_right _ ni'))⟩
  omega
