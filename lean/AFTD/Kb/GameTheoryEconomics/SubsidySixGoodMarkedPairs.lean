import AFTD.Prelude

/-!
# subsidy_six_good_marked_pairs

Topic: fair_division   Node: 926442b8f8e0

Provenance: helper lemma. OP-4525, IN-2862. Counting lemma for residual omission scores of four piles, two singletons and two pairs, prompted by experiments 81258 and 81269.

For each ordered pair A,B of disjoint two-element subsets of six goods give a real rank M(A,B) symmetric under exchanging A and B, and a mark p(A,B) outside B. Some disjoint pairs A,B admit both of the following replacements. With A fixed, replace B by a different pair C disjoint from A, so the new rank is at least as large and p(A,C) is outside B. With B fixed, replace A by a different pair disjoint from B, again without decreasing the rank and with its new mark outside A. The two replacement pairs may differ.
-/

set_option maxHeartbeats 1500000
namespace SubsidyMark
open Finset
abbrev D := Finset (Fin 6)
def pairs := (univ : Finset (Fin 6)).powersetCard 2
def edges := (pairs ×ˢ pairs).filter fun e => Disjoint e.1 e.2
lemma edge (A B : D) : (A,B) ∈ edges ↔ A.card = 2 ∧ B.card = 2 ∧ Disjoint A B := by
  simp [edges,pairs,mem_powersetCard,and_assoc]
lemma swap {A B : D} (h : (A,B) ∈ edges) : (B,A) ∈ edges := by
  rw [edge] at *
  exact ⟨h.2.1,h.1,h.2.2.symm⟩
lemma firsts {e : D × D} (h : e ∈ edges) : e.1 ∈ pairs :=
  (mem_product.mp (mem_filter.mp h).1).1
lemma countP : pairs.card = 15 := by
  rw [pairs,card_powersetCard,card_univ,Fintype.card_fin]
  decide
lemma countE : edges.card = 90 := by
  rw [card_eq_sum_card_fiberwise (f := Prod.fst) (t := pairs) (fun _ h => firsts h)]
  have one (A : D) (h : A ∈ pairs) :
      (edges.filter (fun e => e.1 = A)).card = 6 := by
    let T := ((univ : D) \ A).powersetCard 2
    have eq : edges.filter (fun e => e.1 = A) = T.image (fun B => (A,B)) := by
      ext ⟨X,Y⟩
      simp only [mem_filter,edge,mem_image]
      have ha := (mem_powersetCard.mp h).2
      constructor
      · rintro ⟨⟨_,hy,hd⟩,rfl⟩
        exact ⟨Y,mem_powersetCard.mpr ⟨fun x hx => mem_sdiff.mpr ⟨mem_univ _,
          fun hu => disjoint_left.mp hd hu hx⟩,hy⟩,rfl⟩
      · rintro ⟨B,hb,he⟩
        obtain ⟨rfl,rfl⟩ := Prod.mk.inj he
        obtain ⟨sub,card⟩ := mem_powersetCard.mp hb
        exact ⟨⟨ha,card,disjoint_left.mpr fun x hx hy => (mem_sdiff.mp (sub hy)).2 hx⟩,rfl⟩
    rw [eq,card_image_of_injective _ (fun _ _ hh => (Prod.mk.inj hh).2)]
    unfold T
    rw [card_powersetCard,card_sdiff_of_subset (subset_univ _),card_univ,Fintype.card_fin,
      (mem_powersetCard.mp h).2]
    decide
  rw [sum_congr rfl one,sum_const,countP]
  decide

lemma small (S : Finset D) (p : D → Fin 6) (m : D → ℝ)
    (shape : ∀ B ∈ S, B.card = 2 ∧ p B ∉ B)
    (forced : ∀ B ∈ S, ∀ C ∈ S, C ≠ B → m B ≤ m C → p C ∈ B) :
    S.card ≤ 3 := by
  by_cases ne : S.Nonempty
  · obtain ⟨B,hB,hmin⟩ := exists_min_image S m ne
    have inj : Function.Injective (fun C : ↥S => p C) := by
      rintro ⟨C,hC⟩ ⟨D,hD⟩ he
      change p C = p D at he
      by_contra hne
      have cd : C ≠ D := fun h => hne (Subtype.ext h)
      rcases le_total (m C) (m D) with h|h
      · exact (shape C hC).2 (he.symm ▸ forced C hC D hD cd.symm h)
      · exact (shape D hD).2 (he ▸ forced D hD C hC cd h)
    have sub : S.image p ⊆ insert (p B) B := by
      intro y hy
      obtain ⟨C,hC,rfl⟩ := mem_image.mp hy
      by_cases h : C = B
      · simp [h]
      exact mem_insert_of_mem (forced B hB C hC h (hmin C hC))
    have h := card_le_card sub
    rw [card_image_of_injOn (fun x hx y hy he => congrArg Subtype.val
      (inj (show (fun C : ↥S => p C) ⟨x,hx⟩ = (fun C : ↥S => p C) ⟨y,hy⟩ from he))),
      card_insert_of_notMem (shape B hB).2,(shape B hB).1] at h
    exact h
  simp [not_nonempty_iff_eq_empty.mp ne]
end SubsidyMark
namespace SubsidyMark
open Finset
lemma pack (A : D) (S : Finset (D × D)) :
    (S.filter (fun e => e.1 = A)).card = (univ.filter fun B => (A,B) ∈ S).card := by
  have eq : S.filter (fun e => e.1 = A) =
      (univ.filter fun B => (A,B) ∈ S).image (fun B => (A,B)) := by
    ext ⟨X,Y⟩
    by_cases h : X = A
    · simp [h]
    · simp [h,Ne.symm h]
  rw [eq,card_image_of_injective _ (fun _ _ h => (Prod.mk.inj h).2)]

lemma improve (f : D → D → ℝ) (p : D → D → Fin 6)
    (hp : ∀ A B : D, A.card = 2 → B.card = 2 → Disjoint A B → p A B ∉ B)
    (win : D → D → Prop)
    (hw : ∀ A B, win A B → (A,B) ∈ edges → ∀ C, (A,C) ∈ edges → C ≠ B →
      f A B ≤ f A C → p A C ∈ B)
    (cover : ∀ A B, (A,B) ∈ edges → win A B ∨ win B A)
    (u v : D) (hu : (u,v) ∈ edges) (huv : win u v) (hvu : win v u) :
    False := by
  classical
  let W := edges.filter (fun e => win e.1 e.2)
  let S := fun A => univ.filter fun B => (A,B) ∈ W
  have count (A : D) : (S A).card ≤ 3 := by
    have ok (B : D) (h : B ∈ S A) : (A,B) ∈ edges ∧ win A B :=
      mem_filter.mp (mem_filter.mp h).2
    refine small (S A) (p A) (f A) ?_ ?_
    · intro B hB
      obtain ⟨ha,hb,dj⟩ := (edge A B).mp (ok B hB).1
      exact ⟨hb,hp A B ha hb dj⟩
    · exact fun B hB C hC => hw A B (ok B hB).2 (ok B hB).1 C (ok C hC).1
  have total : W.card ≤ 45 := by
    rw [card_eq_sum_card_fiberwise (s := W) (t := pairs) (f := Prod.fst)
      (fun _ h => firsts (mem_filter.mp h).1)]
    calc
      _ ≤ ∑ _ ∈ pairs, 3 := sum_le_sum fun A _ => by rw [pack]; exact count A
      _ = 45 := by rw [sum_const,countP]; decide
  have sub : edges ⊆ W ∪ W.image Prod.swap := by
    rintro ⟨A,B⟩ h
    rcases cover A B h with w|w
    · exact mem_union_left _ (mem_filter.mpr ⟨h,w⟩)
    · exact mem_union_right _ (mem_image.mpr ⟨(B,A),mem_filter.mpr ⟨swap h,w⟩,rfl⟩)
  have pos : 0 < (W ∩ W.image Prod.swap).card :=
    card_pos.mpr ⟨(u,v),mem_inter.mpr ⟨mem_filter.mpr ⟨hu,huv⟩,
      mem_image.mpr ⟨(v,u),mem_filter.mpr ⟨swap hu,hvu⟩,rfl⟩⟩⟩
  have p1 := card_le_card sub
  have p2 := card_union_add_card_inter W (W.image Prod.swap)
  have p3 : (W.image Prod.swap).card ≤ W.card := card_image_le
  rw [countE] at p1
  omega
end SubsidyMark

theorem subsidy_six_good_marked_pairs
    (M : Finset (Fin 6) → Finset (Fin 6) → ℝ)
    (p : Finset (Fin 6) → Finset (Fin 6) → Fin 6)
    (hs : ∀ A B, M A B = M B A)
    (hp : ∀ A B : Finset (Fin 6), A.card = 2 → B.card = 2 → Disjoint A B →
      p A B ∉ B) :
    ∃ A B : Finset (Fin 6), A.card = 2 ∧ B.card = 2 ∧ Disjoint A B ∧
      (∃ C : Finset (Fin 6), C.card = 2 ∧ Disjoint A C ∧ C ≠ B ∧ p A C ∉ B ∧ M A B ≤ M A C) ∧
      (∃ C : Finset (Fin 6), C.card = 2 ∧ Disjoint B C ∧ C ≠ A ∧ p B C ∉ A ∧ M B A ≤ M B C) := by
  classical
  by_contra bad
  obtain ⟨⟨u,v⟩,hu,top⟩ := Finset.exists_max_image SubsidyMark.edges
    (fun e => M e.1 e.2) (Finset.card_pos.mp (by rw [SubsidyMark.countE]; decide))
  let apex (A B : Finset (Fin 6)) := (A = u ∧ B = v) ∨ (A = v ∧ B = u)
  let f := fun A B => if apex A B then M u v + 1 else M A B
  let hit := fun A B => ∃ C : Finset (Fin 6), C.card = 2 ∧ Disjoint A C ∧
    C ≠ B ∧ p A C ∉ B ∧ M A B ≤ M A C
  let win := fun A B => apex A B ∨ ¬hit A B
  refine SubsidyMark.improve f p hp win ?_ ?_ u v hu
    (Or.inl (Or.inl ⟨rfl,rfl⟩)) (Or.inl (Or.inr ⟨rfl,rfl⟩))
  · intro A B w hB C hC ne h
    have t : M A C ≤ M u v := top (A,C) hC
    by_cases w0 : apex A B
    · have w1 : ¬apex A C := by
        have uv : u ≠ v := by
          obtain ⟨ha,_,dj⟩ := (SubsidyMark.edge u v).mp hu
          intro eq
          rw [eq] at dj
          simp [eq,disjoint_self.mp dj] at ha
        unfold apex at w0 ⊢
        grind
      simp only [f,if_pos w0,if_neg w1] at h
      linarith only [t,h]
    have cmp : M A B ≤ M A C := by
      by_cases w1 : apex A C
      · have tt : M A C = M u v := by
          rcases w1 with ⟨rfl,rfl⟩|⟨rfl,rfl⟩
          · rfl
          · apply hs
        rw [tt]
        exact top (A,B) hB
      · simpa [f,w0,w1] using h
    obtain ⟨_,hc,dj⟩ := (SubsidyMark.edge A C).mp hC
    exact Classical.byContradiction fun hc' => (w.resolve_left w0) ⟨C,hc,dj,ne,hc',cmp⟩
  · intro A B e
    obtain ⟨ha,hb,dis⟩ := (SubsidyMark.edge A B).mp e
    by_cases h : hit A B
    · exact Or.inr (Or.inr fun q => bad ⟨A,B,ha,hb,dis,h,q⟩)
    · exact Or.inl (Or.inr h)
