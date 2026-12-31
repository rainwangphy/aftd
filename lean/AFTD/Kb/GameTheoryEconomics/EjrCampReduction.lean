import AFTD.Prelude
import AFTD.Kb.GameTheoryEconomics.EjrCampSubstitution
import AFTD.Kb.GameTheoryEconomics.EjrCampClock
import AFTD.Kb.GameTheoryEconomics.EjrCampAllowance

/-!
# ejr_camp_reduction

Topic: social_choice   Node: 7e11b5f65562

Provenance: helper lemma. IN-3637. OP-22, arXiv:2007.01795 §7.1 Question 2. All-prefix approval rankings by recursive voter partitions. The two adjacent sizes of arXiv:2302.01989 Proposition 8 and the single-size Droop-EJR+ guarantee in arXiv:2508.00811 Theorem 1 do not require one ranking at every size. The general question remains open in arXiv:2612.35194 pp. 2 and 19.

Suppose every nonempty subelectorate and every approval profile on it admits a strict nested plan whenever there is no unanimously approved candidate and each proper subset with two distinct ballots has a candidate shared with the exterior but approved by only some members of the subset. Then every profile on every nonempty subelectorate admits a strict nested plan.
-/

namespace EJRCamp
open Finset
def separated {n m : ℕ} (A : Fin n → Finset (Fin m)) (S : Finset (Fin n)) : Prop :=
  ∀ B ⊂ S, (∃ i ∈ B, ∃ j ∈ B, A i ≠ A j) →
    ∃ i ∈ B, ∃ j ∈ B, ∃ v ∈ S, v ∉ B ∧ ∃ c ∈ A i ∩ A v, c ∉ A j

lemma restore {n m : ℕ} {A : Fin n → Finset (Fin m)} {S : Finset (Fin n)}
    (pos : 0 < S.card) (D : Finset (Fin m)) (sub : D ⊆ common A S)
    (h : ready (fun i => A i \ D) S) : ready A S := by
  obtain ⟨V,mv,v⟩ := ejr_camp_allowance (A:=A) pos le_rfl D
    (fun i si _ hc => (mem_filter.mp (sub hc)).2 i si) h univ (subset_univ _)
    (fun i _ => subset_univ _) (fun k => k) (fun _ _ h => h)
    (fun k _ => (min_le_left _ _).trans (room pos le_rfl)) (fun _ => ∅) (fun _ _ _ => le_rfl)
  exact ⟨V,mv,fun k hk => ⟨by simpa using (v k hk).1,(v k hk).2.2⟩⟩
end EJRCamp
open Finset EJRCamp
set_option maxHeartbeats 900000

theorem ejr_camp_reduction {n m : ℕ}
    (core : ∀ S : Finset (Fin n), 0 < S.card → ∀ A : Fin n → Finset (Fin m),
      common A S = ∅ → separated A S → ready A S)
    (S : Finset (Fin n)) (pos : 0 < S.card) (A : Fin n → Finset (Fin m)) : ready A S := by
  classical
  induction S using Finset.strongInductionOn generalizing A with
  | _ S ih =>
    by_contra bad
    let choices (F : Fin n → Finset (Fin m)) := (S.biUnion F).card
    let holes (F : Fin n → Finset (Fin m)) := ∑ i ∈ S, (m - (F i).card)
    have ex : ∃ b : ℕ, ∃ F : Fin n → Finset (Fin m), ¬ ready F S ∧ choices F = b :=
      ⟨_,A,bad,rfl⟩
    have ex' : ∃ d : ℕ, ∃ F : Fin n → Finset (Fin m),
        ¬ ready F S ∧ choices F = Nat.find ex ∧ holes F = d := by
      obtain ⟨F,e,g⟩ := Nat.find_spec ex
      exact ⟨_,F,e,g,rfl⟩
    obtain ⟨F,no,minC,minH⟩ := Nat.find_spec ex'
    apply no
    apply core S pos F
    · by_contra ne
      obtain ⟨c,hc⟩ := nonempty_iff_ne_empty.mpr ne
      let F' := fun i => F i \ {c}
      have dec : S.biUnion F' ⊂ S.biUnion F := by
        refine ⟨?_,?_⟩
        · intro d hd
          obtain ⟨i,si,id⟩ := mem_biUnion.mp hd
          exact mem_biUnion.mpr ⟨i,si,(mem_sdiff.mp id).1⟩
        intro sub
        obtain ⟨i,si⟩ := card_pos.mp pos
        obtain ⟨j,_,cj⟩ := mem_biUnion.mp (sub (mem_biUnion.mpr
          ⟨i,si,(mem_filter.mp hc).2 i si⟩))
        exact (mem_sdiff.mp cj).2 (mem_singleton_self _)
      have no' : ¬ ready F' S := fun h => no (restore pos {c} (singleton_subset_iff.mpr hc) h)
      have lo := Nat.find_min' ex (show ∃ G, ¬ ready G S ∧ choices G = choices F' from
        ⟨_,no',rfl⟩)
      exact (card_lt_card dec).not_ge (minC.le.trans lo)
    intro B bs unequal
    by_contra none
    let T := B.biUnion F
    let D := common F B
    obtain ⟨i,bi,j,bj,diff⟩ := unequal
    have inside (v) (vb : v ∈ B) : D ⊆ F v ∧ F v ⊆ T :=
      ⟨fun _ hc => (mem_filter.mp hc).2 v vb,fun _ hc => mem_biUnion.mpr ⟨v,vb,hc⟩⟩
    have ext (v) (sv : v ∈ S) (nv : v ∉ B) : F v ∩ T ⊆ D := by
      intro c h
      obtain ⟨cv,ct⟩ := mem_inter.mp h
      obtain ⟨u,ub,cu⟩ := mem_biUnion.mp ct
      exact mem_filter.mpr ⟨mem_univ _,fun w wb => by
        by_contra cw
        exact none ⟨u,ub,w,wb,v,sv,nv,c,mem_inter.mpr ⟨cu,cv⟩,cw⟩⟩
    let H := fun i => if i ∈ B then T else F i
    have inc (v) : F v ⊆ H v := by
      by_cases vb : v ∈ B
      · simpa only [H,if_pos vb] using (inside v vb).2
      simp [H,vb]
    have eq : S.biUnion H = S.biUnion F := by
      apply Subset.antisymm
      · intro c hc
        obtain ⟨v,sv,cv⟩ := mem_biUnion.mp hc
        by_cases vb : v ∈ B
        · simp only [H,if_pos vb] at cv
          obtain ⟨w,wb,cw⟩ := mem_biUnion.mp cv
          exact mem_biUnion.mpr ⟨w,bs.1 wb,cw⟩
        exact mem_biUnion.mpr ⟨v,sv,by simpa only [H,if_neg vb] using cv⟩
      intro c hc
      obtain ⟨v,sv,cv⟩ := mem_biUnion.mp hc
      exact mem_biUnion.mpr ⟨v,sv,inc v cv⟩
    have strict : ∃ v ∈ S, F v ⊂ H v := by
      by_contra! h
      have same (v) (vb : v ∈ B) : F v = T := by
        have q := h v (bs.1 vb)
        have e := Subset.antisymm (inc v) (by by_contra u; exact q ⟨inc v,u⟩)
        simpa only [H,if_pos vb] using e
      exact diff ((same i bi).trans (same j bj).symm)
    have dec : holes H < holes F := by
      unfold holes
      apply Finset.sum_lt_sum
      · exact fun v _ => Nat.sub_le_sub_left (card_le_card (inc v)) m
      obtain ⟨v,vs,lt⟩ := strict
      have sm : (H v).card ≤ m := by simpa using card_le_univ (H v)
      have l := card_lt_card lt
      exact ⟨v,vs,by omega⟩
    have no' : ¬ ready H S := fun h => no (ejr_camp_substitution pos bs.1 D T
      ((inside i bi).1.trans (inside i bi).2) inside ext
      (ih B bs (card_pos.mpr ⟨i,bi⟩) _) h)
    have ch : choices H = Nat.find ex := by unfold choices; rw [eq]; exact minC
    have lo := Nat.find_min' ex' (show ∃ G, ¬ ready G S ∧ choices G = Nat.find ex ∧
      holes G = holes H from ⟨_,no',ch,rfl⟩)
    exact dec.not_ge (minH.le.trans lo)
