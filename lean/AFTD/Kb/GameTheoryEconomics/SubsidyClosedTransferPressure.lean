import AFTD.Prelude

/-!
# subsidy_closed_transfer_pressure

Topic: fair_division   Node: 92fd20fb4f12

Provenance: helper lemma. OP-4525, IN-2974. Localized count for the closed sets in the two-short transfer game, extending the argument behind subsidy_six_good_marked_pairs. Experiments 82789 and 82797.

Let S be a nonempty finite set of states, I a finite set of indices, D(j) a subset of S and G(j) a set of g goods for each j in I. Each state a designates an index f(a) in I with a in D(f(a)) and also belongs to D(j) for at least one other index j in I. For each j in I and a in D(j), X(a) is a two-element subset of G(j), marked by p(a) in X(a). States have real ranks r(a). For each a in S, every two-element subset of G(f(a)) containing p(a) occurs as X(b) for some b in D(f(a)). For b in D(f(a)) different from a with p(b) in X(a), assume r(b)<r(a). Then g times |S| is strictly less than twice the sum of |D(j)| over j in I.
-/

open Finset
namespace SubsidyPressure

lemma local_count {α β : Type} (C D : Finset α) (G : Finset β)
    (X : α → Finset β) (p : α → β) (r : α → ℝ)
    (hsub : C ⊆ D)
    (hshape : ∀ a ∈ D, X a ⊆ G ∧ (X a).card = 2 ∧ p a ∈ X a)
    (hmove : ∀ a ∈ C, ∀ Y : Finset β, Y ⊆ G → Y.card = 2 → p a ∈ Y →
      ∃ b ∈ D, X b = Y)
    (hlow : ∀ a ∈ C, ∀ b ∈ D, b ≠ a → p b ∈ X a → r b < r a) :
    G.card * C.card ≤ 2 * D.card ∧
    (∀ t ∈ D, t ∉ C → (∀ a ∈ C, r a ≤ r t) → G.card * C.card < 2 * D.card) := by
  classical
  by_cases hc : C.Nonempty
  swap
  · rw [not_nonempty_iff_eq_empty.mp hc, card_empty, mul_zero]
    exact ⟨Nat.zero_le _,fun t ht _ _ => by have := card_pos.mpr ⟨t,ht⟩; omega⟩
  let Z := C.image p
  have inj : Set.InjOn p C := by
    intro a ha b hb eq
    by_contra ne
    have hab := hlow a ha b (hsub hb) (Ne.symm ne) (by rw [← eq]; exact (hshape a (hsub ha)).2.2)
    have hba := hlow b hb a (hsub ha) ne (by rw [eq]; exact (hshape b (hsub hb)).2.2)
    exact lt_asymm hab hba
  have zcard : Z.card = C.card := card_image_of_injOn inj
  have zsub : Z ⊆ G := by
    intro x hx
    obtain ⟨a,ha,rfl⟩ := mem_image.mp hx
    exact (hshape a (hsub ha)).1 (hshape a (hsub ha)).2.2
  have cover : G.powersetCard 2 ⊆ D.image X ∪ (G \ Z).powersetCard 2 := by
    intro Y hy
    obtain ⟨sub,card⟩ := mem_powersetCard.mp hy
    by_cases hit : ∃ a ∈ C, p a ∈ Y
    · obtain ⟨a,ha,hp⟩ := hit
      exact mem_union_left _ (mem_image.mpr (hmove a ha Y sub card hp))
    refine mem_union_right _ (mem_powersetCard.mpr ⟨?_,card⟩)
    intro x hx
    refine mem_sdiff.mpr ⟨sub hx,?_⟩
    rintro h
    obtain ⟨a,ha,rfl⟩ := mem_image.mp h
    exact hit ⟨a,ha,hx⟩
  have n := (card_le_card cover).trans (card_union_le _ _)
  rw [card_powersetCard,card_powersetCard] at n
  have n' := n.trans (Nat.add_le_add_right (card_image_le (s:=D) (f:=X)) _)
  have sz := card_sdiff_add_card_eq_card zsub
  rw [zcard] at sz
  have bound : G.card * C.card + (G \ Z).card * C.card ≤ 2 * D.card + C.card := by
    have hh : ((G.card.choose 2 : ℕ) : ℚ) ≤
        (D.card : ℚ) + (((G \ Z).card.choose 2 : ℕ) : ℚ) := by exact_mod_cast n'
    rw [Nat.cast_choose_two,Nat.cast_choose_two] at hh
    rw [← sz] at hh ⊢
    push_cast at hh
    suffices ((G \ Z).card + (C.card : ℚ)) * C.card + (G \ Z).card * (C.card : ℚ) ≤
        2 * (D.card : ℚ) + C.card by exact_mod_cast this
    linarith
  obtain ⟨a,ha,hmin⟩ := exists_min_image C r hc
  obtain ⟨sub,card,hp⟩ := hshape a (hsub ha)
  have extra : ∃ y ∈ X a, y ≠ p a := by
    by_contra! h
    have small : X a ⊆ {p a} := fun y hy => mem_singleton.mpr (h y hy)
    have := card_le_card small
    rw [card_singleton] at this
    omega
  obtain ⟨y,hy,ne⟩ := extra
  have ny : y ∉ Z := by
    intro h
    obtain ⟨b,hb,rfl⟩ := mem_image.mp h
    exact (hmin b hb).not_gt (hlow a ha b (hsub hb) (fun e => ne (congrArg p e)) hy)
  have my : y ∈ G \ Z := mem_sdiff.mpr ⟨sub hy,ny⟩
  constructor
  · have h := Nat.mul_le_mul_right C.card (card_pos.mpr ⟨y,my⟩)
    change 1 * C.card ≤ _ at h
    rw [one_mul] at h
    omega
  intro t ht ht' top
  have mt : p t ∈ G \ Z := by
    obtain ⟨st,_,pt⟩ := hshape t ht
    refine mem_sdiff.mpr ⟨st pt,?_⟩
    intro h
    obtain ⟨b,hb,hb'⟩ := mem_image.mp h
    have eq : p t ∈ X b := hb' ▸ (hshape b (hsub hb)).2.2
    exact (top b hb).not_gt (hlow b hb t ht (fun e => ht' (e.symm ▸ hb)) eq)
  have nt : p t ≠ y := by
    intro h
    exact (top a ha).not_gt (hlow a ha t ht (fun e => ht' (e.symm ▸ ha)) (h.symm ▸ hy))
  have two := one_lt_card_iff.mpr ⟨p t,y,mt,my,nt⟩
  have mult := Nat.mul_le_mul_right C.card two
  have pos := card_pos.mpr hc
  omega

end SubsidyPressure

theorem subsidy_closed_transfer_pressure {α β ι : Type}
    (S : Finset α) (I : Finset ι) (D : ι → Finset α) (G : ι → Finset β)
    (X : α → Finset β) (p : α → β) (r : α → ℝ) (f : α → ι)
    (g : ℕ) (hs : S.Nonempty)
    (hf : ∀ a ∈ S, f a ∈ I ∧ a ∈ D (f a) ∧ ∃ j ∈ I, j ≠ f a ∧ a ∈ D j)
    (hg : ∀ j ∈ I, (G j).card = g)
    (hd : ∀ j ∈ I, D j ⊆ S)
    (hshape : ∀ j ∈ I, ∀ a ∈ D j, X a ⊆ G j ∧ (X a).card = 2 ∧ p a ∈ X a)
    (hmove : ∀ a ∈ S, ∀ Y : Finset β, Y ⊆ G (f a) → Y.card = 2 → p a ∈ Y →
      ∃ b ∈ D (f a), X b = Y)
    (hlow : ∀ a ∈ S, ∀ b ∈ D (f a), b ≠ a → p b ∈ X a → r b < r a) :
    g * S.card < 2 * ∑ i ∈ I, (D i).card := by
  classical
  let C := fun i => S.filter fun a => f a = i
  have h i (hi : i ∈ I) : g * (C i).card ≤ 2 * (D i).card ∧
      (∀ t ∈ D i, t ∉ C i → (∀ a ∈ C i, r a ≤ r t) → g * (C i).card < 2 * (D i).card) := by
    rw [← hg i hi]
    refine SubsidyPressure.local_count _ _ _ X p r ?_ (hshape i hi) ?_ ?_
    · intro a ha
      obtain ⟨ha,eq⟩ := mem_filter.mp ha
      exact eq ▸ (hf a ha).2.1
    · intro a ha
      obtain ⟨ha,eq⟩ := mem_filter.mp ha
      exact eq ▸ hmove a ha
    · intro a ha
      obtain ⟨ha,eq⟩ := mem_filter.mp ha
      exact eq ▸ hlow a ha
  have cnt : S.card = ∑ i ∈ I, (C i).card :=
    card_eq_sum_card_fiberwise (f:=f) (fun a ha => (hf a ha).1)
  rw [cnt,mul_sum,mul_sum]
  refine sum_lt_sum (fun i hi => (h i hi).1) ?_
  obtain ⟨t,ht,top⟩ := exists_max_image S r hs
  obtain ⟨i,hi,ne,ht'⟩ := (hf t ht).2.2
  exact ⟨i,hi,(h i hi).2 t ht' (fun h' => ne (mem_filter.mp h').2.symm)
    fun a ha => top a (hd i hi (by
      obtain ⟨h',eq⟩ := mem_filter.mp ha
      exact eq ▸ (hf a h').2.1))⟩
