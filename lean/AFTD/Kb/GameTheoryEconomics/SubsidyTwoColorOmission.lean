import AFTD.Prelude
import AFTD.Kb.GameTheoryEconomics.SubsidySixGoodMarkedPairs

/-!
# subsidy_two_color_omission

Topic: fair_division   Node: 62a6c2e31cb7

Provenance: helper lemma. OP-4525, IN-3117. Ordered two-donor reduction with independently varying pair columns for subsidy_two_short_eight_residual. Experiments 89188, 89199 and 89204.

Give each ordered choice of two disjoint pairs A,B on six goods a real rank R, two thresholds L,K, and a mark outside both pairs. At fixed A, every other permissible pair C with mark p(A,C) outside B has R(A,C) at most L(A,B). At fixed B, every other permissible pair C with p(C,B) outside A has R(C,B) at most K(A,B). Some ordered choice has rank at most both thresholds. No symmetry between the two pair roles is assumed.
-/

set_option maxHeartbeats 1600000
namespace SubsidyTwoColor
open Finset SubsidyMark

def clear (M : D → D → ℝ) (p : D → D → Fin 6) (A B : D) :=
  ∀ C, (A,C) ∈ edges → C ≠ B → M A B ≤ M A C → p A C ∈ B

noncomputable def winners (M : D → D → ℝ) (p : D → D → Fin 6) :=
  letI := Classical.propDecidable
  edges.filter (fun e => clear M p e.1 e.2)

lemma char (M : D → D → ℝ) (p : D → D → Fin 6) (A B : D) :
    (A,B) ∈ winners M p ↔ (A,B) ∈ edges ∧ clear M p A B := by
  classical
  exact mem_filter

lemma cap (M : D → D → ℝ) (p : D → D → Fin 6)
    (hp : ∀ A B : D, (A,B) ∈ edges → p A B ∉ B) :
    (winners M p).card ≤ 45 := by
  classical
  let W := winners M p
  let S := fun A => univ.filter fun B => (A,B) ∈ W
  have count (A : D) : (S A).card ≤ 3 := by
    have ok (B : D) (h : B ∈ S A) : (A,B) ∈ edges ∧ clear M p A B :=
      (char M p A B).mp (mem_filter.mp h).2
    refine small (S A) (p A) (M A) ?_ ?_
    · intro B h
      exact ⟨((edge A B).mp (ok B h).1).2.1,hp A B (ok B h).1⟩
    · intro B hB C hC
      exact (ok B hB).2 C (ok C hC).1
  change W.card ≤ 45
  rw [card_eq_sum_card_fiberwise (s := W) (t := pairs) (f := Prod.fst)
    (fun _ h => firsts ((char M p _ _).mp h).1)]
  calc
    _ ≤ ∑ _ ∈ pairs, 3 := sum_le_sum fun A _ => by rw [pack]; exact count A
    _ = 45 := by rw [sum_const,countP]; decide
end SubsidyTwoColor
open Finset SubsidyMark SubsidyTwoColor

theorem subsidy_two_color_omission
    (R L K : Finset (Fin 6) → Finset (Fin 6) → ℝ)
    (p : Finset (Fin 6) → Finset (Fin 6) → Fin 6)
    (hp : ∀ A B : Finset (Fin 6), A.card = 2 → B.card = 2 → Disjoint A B →
      p A B ∉ A ∧ p A B ∉ B)
    (hl : ∀ A B : Finset (Fin 6), A.card = 2 → B.card = 2 → Disjoint A B →
      ∀ C : Finset (Fin 6), C.card = 2 → Disjoint A C → C ≠ B → p A C ∉ B → R A C ≤ L A B)
    (hk : ∀ A B : Finset (Fin 6), A.card = 2 → B.card = 2 → Disjoint A B →
      ∀ C : Finset (Fin 6), C.card = 2 → Disjoint C B → C ≠ A → p C B ∉ A → R C B ≤ K A B) :
    ∃ A B : Finset (Fin 6), A.card = 2 ∧ B.card = 2 ∧ Disjoint A B ∧
      R A B ≤ L A B ∧ R A B ≤ K A B := by
  classical
  by_contra none
  obtain ⟨⟨u,v⟩,hu,top⟩ := Finset.exists_max_image edges (fun e => R e.1 e.2)
    (Finset.card_pos.mp (by rw [countE]; decide))
  let M := fun A B => if A = u ∧ B = v then R u v + 1 else R A B
  have cmp (A B C D' : Finset (Fin 6)) (h : (A,B) ∈ edges)
      (he : M A B ≤ M C D') : R A B ≤ R C D' := by
    have le : R A B ≤ R u v := top (A,B) h
    by_cases hit : C = u ∧ D' = v
    · rcases hit with ⟨rfl,rfl⟩
      exact le
    simp only [M, if_neg hit] at he
    split at he
    · linarith only [he,le]
    · exact he
  have peak (A B : Finset (Fin 6)) (h : (A,B) ∈ edges) (hm : M u v ≤ M A B) :
      A = u ∧ B = v := by
    by_contra nh
    have le : R A B ≤ R u v := top (A,B) h
    simp only [M, if_neg nh, and_self, if_true] at hm
    linarith only [hm,le]
  let X := winners M p
  let Y := winners (fun A B => M B A) (fun A B => p B A)
  have sizeX : X.card ≤ 45 := by
    refine cap _ _ ?_
    intro A B h
    obtain ⟨ha,hb,d⟩ := (edge A B).mp h
    exact (hp A B ha hb d).2
  have sizeY : Y.card ≤ 45 := by
    refine cap _ _ ?_
    intro A B h
    obtain ⟨ha,hb,d⟩ := (edge A B).mp h
    exact (hp B A hb ha d.symm).1
  have cover : edges ⊆ X ∪ Y.image Prod.swap := by
    rintro ⟨A,B⟩ h
    obtain ⟨ha,hb,d⟩ := (edge A B).mp h
    by_cases hl' : R A B ≤ L A B
    · apply mem_union_right
      refine mem_image.mpr ⟨(B,A),(char _ _ _ _).mpr ⟨swap h,?_⟩,rfl⟩
      intro C hc ne le
      by_contra hz
      obtain ⟨_,cc,dc⟩ := (edge B C).mp hc
      exact none ⟨A,B,ha,hb,d,hl',(cmp A B C B h le).trans (hk A B ha hb d C cc dc.symm ne hz)⟩
    · apply mem_union_left
      refine (char _ _ _ _).mpr ⟨h,?_⟩
      intro C hc ne le
      by_contra hz
      obtain ⟨_,cc,dc⟩ := (edge A C).mp hc
      exact hl' ((cmp A B A C h le).trans (hl A B ha hb d C cc dc ne hz))
  have joint : 0 < (X ∩ Y.image Prod.swap).card := by
    refine card_pos.mpr ⟨(u,v),mem_inter.mpr ⟨?_,?_⟩⟩
    · refine (char _ _ _ _).mpr ⟨hu,?_⟩
      intro C hc ne le
      exact (ne (peak u C hc le).2).elim
    · refine mem_image.mpr ⟨(v,u),(char _ _ _ _).mpr ⟨swap hu,?_⟩,rfl⟩
      intro C hc ne le
      exact (ne (peak C v (swap hc) le).1).elim
  have h1 := card_le_card cover
  have h2 := card_union_add_card_inter X (Y.image Prod.swap)
  have h3 : (Y.image Prod.swap).card ≤ Y.card := card_image_le
  rw [countE] at h1
  omega
