import AFTD.Prelude
import AFTD.Kb.GameTheoryEconomics.EjrRankingBarrierIff
import AFTD.Kb.GameTheoryEconomics.EjrBarrierAlternative

/-!
# ejr_barrier_requires_joint

Topic: social_choice   Node: d3758a4e1d89

Provenance: original. Related work: IN-3681, OP-22. All-prefix EJR, arXiv:2007.01795 §7.1 Q2. The status and the impossibility with weak Pareto optimality are in arXiv:2612.35194 pp. 2, 13 and 19. The adjacent-size guarantee of arXiv:2302.01989 Proposition 8 leaves compatibility across all deadlines open. Cut and counting arguments for ejr_committee_monotone_chain_exists and ejr_camp_pair_funding.

There exist a type J, a Fintype instance on J, a decidable equality on J and functions W and T from J to EJRBarrier.Ballot 12 (sets of candidates among twelve) satisfying the following three conditions together. First EJRBarrier.blocks W T holds. Each T j is nonempty of size at most |W j| and is not contained in W j, and every permutation has some W j as a prefix set. Second, there exists a function a from J to the natural numbers such that for every finite subset F of J satisfying EJRBarrier.compatible W T F, the sum over i in F of a i times |W i| is strictly less than the sum over all i in J of a i times |T i|. Third, for every function a from J to the natural numbers there is a finite subset F of J such that EJRBarrier.compatible W T {i,j} holds for all i in F and all j in F including i equal to j, and the sum over all i in J of a i times |T i| is at most the sum over i in F of a i times |W i|. For a finite set H of indices, EJRBarrier.compatible W T H means that for every j in H the union of the T i for i in H meets W j in fewer than |T j| candidates.
-/

namespace EJRBarrier.Trade
open Finset
abbrev P := Ballot 12
def C : P := {0,1,2,3}
def B : P := {4}
def D : P := {5,6,7,8,9,10,11}

def tag (W T : P) : Prop :=
  (W.card = 3 ∧ T.card = 3 ∧ T ⊆ C ∧ ¬W ⊆ C ∧ ¬W ⊆ T ∪ B ∧ ¬W ⊆ T ∪ D) ∨
  (W.card = 3 ∧ T = B ∧ W ⊆ D) ∨
  (W.card = 6 ∧ T.card = 4 ∧ T ⊆ D ∧ Disjoint W T ∧ 3 ≤ (W ∩ C).card)
instance (W T : P) : Decidable (tag W T) := by unfold tag; infer_instance
abbrev Idx := {p : P × P // tag p.1 p.2}
def w (i : Idx) := i.val.1
def t (i : Idx) := i.val.2
lemma tags (i : Idx) : tag (w i) (t i) := i.property

lemma hit (σ : Equiv.Perm (Fin 12)) :
    ∃ i, w i = univ.filter fun c => (σ c).val < (w i).card := by
  let X := univ.filter fun c => (σ c).val < 3
  let Y := univ.filter fun c => (σ c).val < 6
  have x : X.card = 3 := prefix_card σ 3 (by decide)
  have y : Y.card = 6 := prefix_card σ 6 (by decide)
  by_cases h : X ⊆ C
  · have xy : X ⊆ Y := fun _ hu => mem_filter.mpr
      ⟨mem_univ _,lt_trans (mem_filter.mp hu).2 (by decide : 3 < 6)⟩
    have yc := card_le_card (subset_inter xy h)
    rw [x] at yc
    have yd : (Y ∩ D).card ≤ 3 := by
      have hd : Disjoint (Y ∩ C) (Y ∩ D) :=
        (show Disjoint C D by decide).mono inter_subset_right inter_subset_right
      have le := card_le_card (union_subset (inter_subset_left (s₂:=C) (s₁:=Y)) (inter_subset_left (s₂:=D)))
      rw [card_union_of_disjoint hd] at le
      omega
    have yd' : 4 ≤ (D \ Y).card := by
      have yy := card_sdiff_add_card_inter D Y; rw [inter_comm] at yy
      have : D.card = 7 := by decide
      omega
    obtain ⟨U,u,uc⟩ := exists_subset_card_eq yd'
    have dis : Disjoint Y U := disjoint_left.mpr (fun _ a b => (mem_sdiff.mp (u b)).2 a)
    have p : tag Y U := Or.inr (Or.inr ⟨y,uc,u.trans sdiff_subset,dis,yc⟩)
    refine ⟨⟨(Y,U),p⟩,?_⟩
    change Y = univ.filter fun c => (σ c).val < Y.card
    rw [y]
  suffices ∃ T, tag X T by
    obtain ⟨T,p⟩ := this
    refine ⟨⟨(X,T),p⟩,?_⟩
    change X = univ.filter fun c => (σ c).val < X.card
    rw [x]
  by_cases xd : X ⊆ D
  · exact ⟨B,Or.inr (Or.inl ⟨x,rfl,xd⟩)⟩
  by_cases z : (X ∩ C).Nonempty
  · obtain ⟨a,ha⟩ := z
    obtain ⟨ax,ac⟩ := mem_inter.mp ha
    have nc : (C.erase a).card = 3 := by rw [card_erase_of_mem ac]; decide
    have no (U : P) (dis : Disjoint C U) : ¬ X ⊆ C.erase a ∪ U := by
      intro sub
      rcases mem_union.mp (sub ax) with l|r
      · exact (mem_erase.mp l).1 rfl
      exact disjoint_left.mp dis ac r
    exact ⟨C.erase a,Or.inl ⟨x,nc,erase_subset _ _,h,no B (by decide),no D (by decide)⟩⟩
  have no (U : P) (sub : X ⊆ {0,1,2} ∪ U) : X ⊆ U := by
    intro a ha
    rcases mem_union.mp (sub ha) with l|r
    · exact False.elim (z ⟨a,mem_inter.mpr ⟨ha,(show ({0,1,2}:P) ⊆ C by decide) l⟩⟩)
    exact r
  have xb : ¬X ⊆ B := by
    intro l
    have := card_le_card l
    rw [x,show B.card = 1 by decide] at this
    omega
  exact ⟨{0,1,2},Or.inl ⟨x,by decide,by decide,h,fun h' => xb (no _ h'),fun h' => xd (no _ h')⟩⟩

lemma elig {W T V U : P} (a : tag W T) (b : tag V U)
    (same : (T.card ≠ 4 ∧ U.card ≠ 4) ∨ (T.card ≠ 1 ∧ U.card ≠ 1)) :
    ((T ∪ U) ∩ W).card < T.card := by
  have bc : B.card = 1 := by decide
  rcases a with ⟨hw,ht,tc,nc,nb,nd⟩|⟨hw,rfl,wd⟩|⟨hw,ht,td,dis,yc⟩
  · rw [ht,← hw]
    apply card_lt_card
    refine ⟨inter_subset_right,fun sub => ?_⟩
    have le := sub.trans inter_subset_left
    rcases b with ⟨_,_,uc,_⟩|⟨_,rfl,_⟩|⟨_,_,ud,_⟩
    · exact nc (le.trans (union_subset tc uc))
    · exact nb le
    exact nd (le.trans (union_subset_union_right ud))
  · have h : Disjoint (B ∪ U) W := by
      apply Disjoint.mono_right wd
      apply disjoint_union_left.mpr
      refine ⟨by decide,?_⟩
      rcases b with ⟨_,_,uc,_⟩|⟨_,rfl,_⟩|⟨_,uh,_⟩
      · exact (show Disjoint C D by decide).mono_left uc
      · decide
      omega
    rw [disjoint_iff_inter_eq_empty.mp h,card_empty,bc]
    decide
  · rw [union_inter_distrib_right,disjoint_iff_inter_eq_empty.mp dis.symm,empty_union,ht]
    rcases b with ⟨_,hu,_⟩|⟨_,rfl,_⟩|⟨_,_,ud,_⟩
    · exact (card_le_card inter_subset_left).trans_lt (by omega)
    · omega
    have dd : Disjoint C D := by decide
    have hh : Disjoint (U ∩ W) (W ∩ C) := dd.symm.mono
      (inter_subset_left.trans ud) inter_subset_right
    have le : ((U ∩ W) ∪ (W ∩ C)).card ≤ W.card :=
      card_le_card (union_subset inter_subset_right inter_subset_left)
    rw [card_union_of_disjoint hh] at le
    omega

lemma block : blocks w t := by
  refine ⟨fun i => ?_,hit⟩
  have a := tags i
  have bc : B.card = 1 := by decide
  have h : 0 < (t i).card ∧ (t i).card ≤ (w i).card := by
    rcases a with ⟨x,y,_⟩|⟨x,y,_⟩|⟨x,y,_⟩ <;> rw [y,x] <;> omega
  refine ⟨card_pos.mp h.1,h.2,fun L => ?_⟩
  have e := elig a a (by omega)
  exact e.not_ge (card_le_card (subset_inter subset_union_left L))

def one : Idx := ⟨({0,1,4},{0,2,3}),by decide⟩
def two : Idx := ⟨({0,2,4},{0,1,3}),by decide⟩
def three : Idx := ⟨({0,1,2,3,4,5},{6,7,8,9}),by decide⟩
lemma fail3 {F : Finset Idx} (good : compatible w t F)
    (a : one ∈ F) (b : two ∈ F) (c : three ∈ F) : False := by
  have sub : t one ∪ t two ⊆ F.biUnion t :=
    union_subset (fun _ h => mem_biUnion.mpr ⟨one,a,h⟩) (fun _ h => mem_biUnion.mpr ⟨two,b,h⟩)
  have le := (card_le_card (inter_subset_inter sub (Subset.rfl : w three ⊆ w three))).trans_lt
    (good three c)
  exact (show ¬ ((t one ∪ t two) ∩ w three).card < (t three).card by decide) le

lemma exactWeight [Fintype Idx] :
    ∃ a : Idx → ℕ, ∀ F : Finset Idx, compatible w t F →
      (∑ i ∈ F, a i * (w i).card) < ∑ i, a i * (t i).card := by
  classical
  let a (i : Idx) := (if i = one then 1 else 0 : ℕ) + (if i = two then 1 else 0 : ℕ) +
    (if i = three then 1 else 0 : ℕ)
  refine ⟨a,fun F h => ?_⟩
  have neg := fail3 h
  simp only [a,add_mul,ite_mul,one_mul,zero_mul,sum_add_distrib,Finset.sum_ite_eq',
    mem_univ,if_true]
  rw [show (w one).card = 3 by decide,show (w two).card = 3 by decide,
    show (w three).card = 6 by decide,show (t one).card = 3 by decide,
    show (t two).card = 3 by decide,show (t three).card = 4 by decide]
  split_ifs <;> first | omega | exact (neg (by assumption) (by assumption) (by assumption)).elim

lemma pairs {F : Finset Idx} (h : (∀ i ∈ F, (t i).card ≠ 4) ∨ (∀ i ∈ F, (t i).card ≠ 1)) :
    ∀ i ∈ F, ∀ j ∈ F, compatible w t {i,j} := by
  intro i hi j hj
  have ok (p q : Idx) (hp : p ∈ F) (hq : q ∈ F) :=
    elig (tags p) (tags q) (h.imp (fun u => ⟨u p hp,u q hq⟩) (fun u => ⟨u p hp,u q hq⟩))
  intro k hk
  simp only [biUnion_insert, singleton_biUnion]
  rcases mem_insert.mp hk with rfl|p
  · exact ok k j hi hj
  have eq := mem_singleton.mp p
  subst k
  rw [union_comm]
  exact ok j i hj hi

lemma joint [Fintype Idx] (a : Idx → ℕ) :
    ∃ F : Finset Idx, (∀ i ∈ F, ∀ j ∈ F, compatible w t {i,j}) ∧
      (∑ i, a i * (t i).card) ≤ ∑ i ∈ F, a i * (w i).card := by
  let L := univ.filter fun i => (t i).card ≠ 4
  let R := univ.filter fun i => (t i).card ≠ 1
  have eq : 3*(∑ i, a i * (t i).card) =
      (∑ i ∈ L, a i * (w i).card) + 2*(∑ i ∈ R, a i * (w i).card) := by
    unfold L R
    rw [sum_filter,sum_filter,mul_sum,mul_sum,← sum_add_distrib]
    apply sum_congr rfl
    intro i _
    rcases tags i with ⟨x,y,_⟩|⟨x,y,_⟩|⟨x,y,_⟩ <;> rw [y,x] <;>
      norm_num [show B.card = 1 by decide] <;> omega
  by_cases h : (∑ i, a i * (t i).card) ≤ ∑ i ∈ L, a i * (w i).card
  · exact ⟨L,pairs (Or.inl fun _ hi => (mem_filter.mp hi).2),h⟩
  exact ⟨R,pairs (Or.inr fun _ hi => (mem_filter.mp hi).2),by omega⟩
end EJRBarrier.Trade

open Finset EJRBarrier EJRBarrier.Trade

theorem ejr_barrier_requires_joint :
    ∃ (J : Type) (_ : Fintype J) (_ : DecidableEq J) (W T : J → Ballot 12),
      blocks W T ∧
      (∃ a : J → ℕ, ∀ F : Finset J, compatible W T F →
        (∑ i ∈ F, a i * (W i).card) < ∑ i, a i * (T i).card) ∧
      (∀ a : J → ℕ, ∃ F : Finset J, (∀ i ∈ F, ∀ j ∈ F, compatible W T {i,j}) ∧
        (∑ i, a i * (T i).card) ≤ ∑ i ∈ F, a i * (W i).card) := by
  exact ⟨Idx,inferInstance,inferInstance,w,t,block,exactWeight,joint⟩
