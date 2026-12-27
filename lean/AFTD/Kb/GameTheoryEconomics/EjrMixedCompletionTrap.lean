import AFTD.Prelude
import AFTD.Kb.GameTheoryEconomics.IsEjrCommittee
import AFTD.Kb.GameTheoryEconomics.IsEjrCohesiveGroup

/-!
# ejr_mixed_completion_trap

Topic: social_choice   Node: 3800d3193adb

Provenance: original. Related work: OP-22, arXiv:2007.01795, open question 2. AFTD experiments 83219 and 83222. This tests whether satisfying all representation claims with correct average budgets suffices to extend a prescribed prefix.

There is an approval profile A on 40 voters and 21 candidates and there are two nondecreasing sequences of candidate sets S and T indexed by the natural numbers, ordered by inclusion. The set W consists of the first five candidates in numerical order, starting at zero. Every initial segment of the numerical order through size five inclusive satisfies EJR at its size. Both S(5) and T(5) equal W. At every natural k from 5 to 21 inclusive, the sum of the cardinalities of S(k) and T(k) is at most twice k. At each such k, for each natural r ≥ 1 and each r-cohesive voter group G at k, some member of G approves at least r candidates in S(k) and some possibly different member of G approves at least r candidates in T(k). Yet there are no candidate sets U and V with W ⊆ U ⊆ V satisfying EJR at sizes 8 and 10 respectively.
-/

namespace EJRMixed
open Finset

private def col (j : Fin 4) : Finset (Fin 21) :=
  {⟨5+j.val,by omega⟩,⟨9+j.val,by omega⟩}
private def cell (j : Fin 4) (b : Fin 2) : Fin 21 := ⟨13+4*b.val+j.val,by omega⟩
private def row (b : Fin 2) : Finset (Fin 21) := univ.image (fun j => cell j b)
private def older (i : Fin 40) : Fin 4 := ⟨i.val/4%4,by omega⟩
private def side (i : Fin 40) : Fin 2 := ⟨i.val/2%2,by omega⟩
private def prof (i : Fin 40) : Finset (Fin 21) :=
  if i.val < 16 then insert (⟨(older i).val,by omega⟩ : Fin 21) (col (older i))
  else if i.val < 32 then insert (cell (older i) (side i)) (col (older i))
  else if i.val < 35 then row 0
  else if i.val < 38 then row 1
  else {4}

private def W : Finset (Fin 21) := {0,1,2,3,4}
private def X : Finset (Fin 21) := insert 13 (insert 17 W)
private def Y : Finset (Fin 21) := {0,1,2,3,4,5,6,7,8}
private def Z : Finset (Fin 21) := insert 13 (insert 17 Y)
private def D : Finset (Fin 21) := insert 9 (insert 10 (insert 11 (insert 12 Z)))
private def S (k : ℕ) := if k ≤ 7 then W else if k ≤ 9 then X else if k ≤ 14 then Z else D
private def T (k : ℕ) := if k ≤ 7 then W else if k ≤ 12 then Y else if k ≤ 14 then Z else D

private lemma sm : Monotone S := by
  intro a b ab
  unfold S
  split_ifs <;> first | exact Subset.rfl | omega | decide
private lemma tm : Monotone T := by
  intro a b ab
  unfold T
  split_ifs <;> first | exact Subset.rfl | omega | decide
private lemma cost (k : ℕ) (lo : 5 ≤ k) : (S k).card + (T k).card ≤ 2*k := by
  have cw : W.card = 5 := by decide
  have cx : X.card = 7 := by decide
  have cy : Y.card = 9 := by decide
  have cz : Z.card = 11 := by decide
  have cd : D.card = 15 := by decide
  unfold S T
  split_ifs <;> omega

private def test (V : Finset (Fin 21)) (t : ℕ) : Prop :=
  ∀ c ∉ V, ∀ r : Fin 5, 1 ≤ r.val →
    t * (univ.filter fun i => c ∈ prof i ∧ (prof i ∩ V).card < r.val).card ≤ r.val * 40

set_option maxRecDepth 4096 in
set_option maxHeartbeats 3000000 in
private lemma atW : test W 8 := by unfold test; decide +kernel
set_option maxRecDepth 4096 in
set_option maxHeartbeats 3000000 in
private lemma atX : test X 10 := by unfold test; decide +kernel
set_option maxRecDepth 4096 in
set_option maxHeartbeats 3000000 in
private lemma atY : test Y 13 := by unfold test; decide +kernel
set_option maxRecDepth 4096 in
set_option maxHeartbeats 3000000 in
private lemma atZ : test Z 15 := by unfold test; decide +kernel
set_option maxRecDepth 4096 in
set_option maxHeartbeats 3000000 in
private lemma atD : test D 22 := by unfold test; decide +kernel

private def pays (k : ℕ) (V : Finset (Fin 21)) : Prop :=
  ∀ r, 1 ≤ r → ∀ G, is_ejr_cohesive_group prof k r G →
    ∃ i ∈ G, r ≤ (prof i ∩ V).card

private lemma useful {V : Finset (Fin 21)} {t k : ℕ} (ck : k < t) (pass : test V t) :
    pays k V := by
  intro r hr G g
  by_contra! bad
  have pos : 0 < G.card := by
    have big := lt_of_lt_of_le (Nat.mul_pos hr (by decide : 0 < 40)) g.1
    by_contra! no
    rw [show G.card = 0 by omega,zero_mul] at big
    omega
  obtain ⟨i,hi⟩ := card_pos.mp pos
  have size : r ≤ 4 := by
    have small (v : Fin 40) : (prof v).card ≤ 4 := by fin_cases v <;> decide
    refine g.2.trans ((card_le_card ?_).trans (small i))
    intro c hc
    exact (mem_filter.mp hc).2 i hi
  obtain ⟨c,app,miss⟩ : ∃ c ∈ (univ.filter fun c => ∀ j ∈ G, c ∈ prof j), c ∉ V := by
    apply not_subset.mp
    intro sub
    exact (bad i hi).not_ge (g.2.trans (card_le_card (subset_inter
      (fun c hc => (mem_filter.mp hc).2 i hi) sub)))
  have cost := pass c miss ⟨r,by omega⟩ hr
  have gt : G.card*k < t*G.card := by rw [mul_comm t]; exact Nat.mul_lt_mul_of_pos_left ck pos
  apply (lt_of_le_of_lt g.1 gt).not_ge
  refine le_trans (Nat.mul_le_mul_left _ (card_le_card ?_)) cost
  exact fun j hj => mem_filter.mpr ⟨mem_univ _,(mem_filter.mp app).2 j hj,bad j hj⟩

private lemma service (k : ℕ) (hk : k ≤ 21) : pays k (S k) ∧ pays k (T k) := by
  constructor
  · unfold S
    split_ifs
    · exact useful (by omega) atW
    · exact useful (by omega) atX
    · exact useful (by omega) atZ
    · exact useful (by omega) atD
  unfold T
  split_ifs
  · exact useful (by omega) atW
  · exact useful (by omega) atY
  · exact useful (by omega) atZ
  · exact useful (by omega) atD

private def group (j : Fin 4) (b : Fin 2) :=
  univ.filter fun i : Fin 40 => cell j b ∈ prof i
private def bundle (j : Fin 4) :=
  univ.filter fun i : Fin 40 => col j ⊆ prof i

set_option maxHeartbeats 4000000 in
private lemma early_data (j : Fin 4) (b : Fin 2) :
    (group j b).card = 5 ∧ ∀ i ∈ group j b, prof i ⊆ col j ∪ row b := by
  fin_cases j <;> fin_cases b <;> decide +kernel

set_option maxHeartbeats 4000000 in
private lemma late_data (j : Fin 4) :
    (bundle j).card = 8 ∧ (col j).card = 2 ∧
      ∀ i ∈ bundle j, (prof i \ col j).card ≤ 1 := by
  fin_cases j <;> decide +kernel

private lemma early_hit (U : Finset (Fin 21)) (ej : is_ejr_committee prof 8 U)
    (j : Fin 4) (miss : ¬(U ∩ col j).Nonempty) (b : Fin 2) :
    (U ∩ row b).Nonempty := by
  obtain ⟨size,shape⟩ := early_data j b
  have g : is_ejr_cohesive_group prof 8 1 (group j b) := by
    refine ⟨by rw [size],card_pos.mpr ⟨cell j b,mem_filter.mpr ⟨mem_univ _,?_⟩⟩⟩
    exact fun i hi => (mem_filter.mp hi).2
  obtain ⟨i,hi,hc⟩ := ej.2 1 le_rfl _ g
  obtain ⟨c,hc⟩ := card_pos.mp hc
  obtain ⟨ap,win⟩ := mem_inter.mp hc
  rcases mem_union.mp (shape i hi ap) with x|y
  · exact (miss ⟨c,mem_inter.mpr ⟨win,x⟩⟩).elim
  exact ⟨c,mem_inter.mpr ⟨win,y⟩⟩

private lemma late_hit (U : Finset (Fin 21)) (ej : is_ejr_committee prof 10 U)
    (j : Fin 4) : (U ∩ col j).Nonempty := by
  obtain ⟨size,pair,shape⟩ := late_data j
  have g : is_ejr_cohesive_group prof 10 2 (bundle j) := by
    refine ⟨by rw [size],pair.ge.trans (card_le_card ?_)⟩
    intro c hc
    exact mem_filter.mpr ⟨mem_univ _,fun i hi => (mem_filter.mp hi).2 hc⟩
  obtain ⟨i,hi,l⟩ := ej.2 2 (by decide) _ g
  by_contra no
  have sub : prof i ∩ U ⊆ prof i \ col j := by
    intro c hc
    obtain ⟨app,win⟩ := mem_inter.mp hc
    exact mem_sdiff.mpr ⟨app,fun ht => no ⟨c,mem_inter.mpr ⟨win,ht⟩⟩⟩
  exact (show ¬ 2 ≤ 1 by decide) (l.trans ((card_le_card sub).trans (shape i hi)))

private def columns := W ∪ col 0 ∪ col 1 ∪ col 2 ∪ col 3

private lemma count (U : Finset (Fin 21)) (B C : Finset (Fin 21)) (d : Disjoint B C) :
    (U ∩ B).card + (U ∩ C).card = (U ∩ (B ∪ C)).card := by
  rw [inter_union_distrib_left,card_union_of_disjoint]
  exact d.mono inter_subset_right inter_subset_right

private lemma four (U : Finset (Fin 21)) (init : W ⊆ U)
    (hit : ∀ j : Fin 4, (U ∩ col j).Nonempty) : 9 ≤ (U ∩ columns).card := by
  unfold columns
  rw [← count U _ (col 3) (by decide),← count U _ (col 2) (by decide),
    ← count U _ (col 1) (by decide),← count U _ (col 0) (by decide),inter_eq_right.mpr init,
    show W.card = 5 by decide]
  have a := card_pos.mpr (hit 0)
  have b := card_pos.mpr (hit 1)
  have c := card_pos.mpr (hit 2)
  have d := card_pos.mpr (hit 3)
  omega

private lemma conflict (U V : Finset (Fin 21)) (init : W ⊆ U) (uv : U ⊆ V)
    (early : is_ejr_committee prof 8 U) (late : is_ejr_committee prof 10 V) : False := by
  obtain ⟨j,miss⟩ : ∃ j : Fin 4, ¬(U ∩ col j).Nonempty := by
    by_contra no
    have all (j : Fin 4) : (U ∩ col j).Nonempty := Classical.byContradiction (fun h => no ⟨j,h⟩)
    have bad : 9 ≤ 8 := (four U init all).trans ((card_le_card inter_subset_left).trans early.1.le)
    omega
  have colcost := four V (init.trans uv) (late_hit V late)
  have rowcost (b : Fin 2) : 0 < (V ∩ row b).card :=
    card_pos.mpr ((early_hit U early j miss b).mono (inter_subset_inter_right uv))
  have bound : (V ∩ (columns ∪ row 0 ∪ row 1)).card ≤ 10 :=
    (card_le_card inter_subset_left).trans late.1.le
  rw [← count V _ (row 1) (by decide),← count V _ (row 0) (by decide)] at bound
  have x := rowcost 0
  have y := rowcost 1
  omega

set_option maxHeartbeats 2000000 in
private lemma start {k : ℕ} (hk : k ≤ 5) :
    is_ejr_committee prof k (univ.filter fun c => c.val < k) := by
  refine ⟨by rw [Fin.card_filter_val_lt, min_eq_right (show k ≤ 21 by omega)],?_⟩
  by_cases h : k = 5
  · subst k
    have eq : (univ.filter fun c : Fin 21 => c.val < 5) = W := by decide
    rw [eq]
    exact useful (k := 5) (t := 8) (by decide) atW
  intro r hr G hg
  obtain ⟨c,hc⟩ := card_pos.mp (hr.trans hg.2)
  have small (x : Fin 21) : (univ.filter fun i => x ∈ prof i).card ≤ 8 := by
    fin_cases x <;> decide +kernel
  have le : G.card ≤ 8 := le_trans (card_le_card (fun i hi =>
    mem_filter.mpr ⟨mem_univ _,(mem_filter.mp hc).2 i hi⟩)) (small c)
  have stop := hg.1.trans (Nat.mul_le_mul le (show k ≤ 4 by omega))
  omega
end EJRMixed

open EJRMixed
set_option maxHeartbeats 1000000 in

theorem ejr_mixed_completion_trap :
    ∃ (A : Fin 40 → Finset (Fin 21)) (S T : ℕ → Finset (Fin 21)),
      let W := Finset.univ.filter fun c : Fin 21 => c.val < 5
      (∀ k ≤ 5, is_ejr_committee A k (Finset.univ.filter fun c => c.val < k)) ∧
      Monotone S ∧ Monotone T ∧ S 5 = W ∧ T 5 = W ∧
      (∀ k, 5 ≤ k → k ≤ 21 → (S k).card + (T k).card ≤ 2*k ∧
        ∀ r, 1 ≤ r → ∀ G, is_ejr_cohesive_group A k r G →
          (∃ i ∈ G, r ≤ (A i ∩ S k).card) ∧ (∃ i ∈ G, r ≤ (A i ∩ T k).card)) ∧
      ¬ ∃ U V, W ⊆ U ∧ U ⊆ V ∧ is_ejr_committee A 8 U ∧ is_ejr_committee A 10 V := by
  have eq : (Finset.univ.filter fun c : Fin 21 => c.val < 5) = W := by decide
  refine ⟨prof,S,T,fun _ hk => start hk,sm,tm,?_,?_,?_,?_⟩
  · rw [eq]; rfl
  · rw [eq]; rfl
  · intro k lo hi
    obtain ⟨s,t⟩ := service k hi
    exact ⟨cost k lo,fun r hr G g => ⟨s r hr G g,t r hr G g⟩⟩
  · rw [eq]
    rintro ⟨U,V,init,uv,a,b⟩
    exact conflict U V init uv a b
