import AFTD.Prelude
import AFTD.Kb.Tcs.TwoImmuneSharpEdgeBoundAtMostOneEdgeBetweenNoncubicVertices
import AFTD.Kb.Tcs.TwoImmuneBipartiteCubicSideSharpEdgeBound
import AFTD.Kb.Tcs.F
import AFTD.Kb.Tcs.G
import AFTD.Kb.Tcs.M

/-!
# two_direct_one_critical_side_has_coloring

Topic: graphs   Node: fbb5babedb41

Provenance: helper lemma. OP-2092, arXiv:2611.26556 Question 1. Critical-side reduction for incidence colorings with two direct edges.

A terminal two-edge incidence system admits a nonconstant coloring of error at most two when one critical set contains the first edge and separates the endpoints of the second.
-/

open Finset
open scoped Classical
noncomputable section
namespace CriticalWing2092
variable {H L : Type} [DecidableEq H] [DecidableEq L]

-- Outside one contracted monochromatic set, pin a single row red.
theorem outside_paint (X : Finset H) (N P : H → Finset L) (d : H) (dx : d ∈ X)
    (own : ∀ i ∈ X, P i ⊆ N i ∧ (N i).card - (if i=d then 1 else 5) ≤ (P i).card)
    (dis : ∀ i ∈ X, ∀ j ∈ X, i ≠ j → Disjoint (P i) (P j)) :
    ∃ (R : Set H) (T : Set L), R ⊆ (X : Set H) ∧ d ∈ R ∧ T ⊆ (X.biUnion P : Set L) ∧
      ∀ i ∈ X, ImmuneOne2092.errors N R T i ≤ if i=d then 1 else 2 := by
  classical
  let Q (i : H) := N i \ P i
  let paint (R : Set H) : Set L := {l | ∃ i ∈ X, i ∈ R ∧ l ∈ P i}
  let F : Set H →o Set H := {
    toFun := fun R => {i | i ∈ X ∧ (i=d ∨ 3 ≤ ((Q i).filter (fun l => l ∈ paint R)).card)}
    monotone' := by
      intro R R' sub i hi
      refine ⟨hi.1,hi.2.imp_right (fun k => k.trans (Finset.card_le_card ?_))⟩
      intro l hl
      obtain ⟨lq,j,jx,jr,lp⟩ := Finset.mem_filter.mp hl
      exact Finset.mem_filter.mpr ⟨lq,j,jx,sub jr,lp⟩ }
  let R := F.lfp
  let T := paint R
  have fix (i : H) : i ∈ R ↔ i ∈ X ∧ (i=d ∨ 3 ≤ ((Q i).filter (fun l => l ∈ T)).card) := by
    change i ∈ R ↔ i ∈ F R
    rw [show F R=R from F.map_lfp]
  have same {i : H} (ix : i ∈ X) {l : L} (lp : l ∈ P i) : l ∈ T ↔ i ∈ R := by
    constructor
    · rintro ⟨j,jx,jr,lj⟩
      by_contra h
      have ne : i ≠ j := fun eq => h (eq ▸ jr)
      exact Finset.disjoint_left.mp (dis i ix j jx ne) lp lj
    · exact fun ir => ⟨i,ix,ir,lp⟩
  refine ⟨R,T,fun i hi => ((fix i).mp hi).1,(fix d).mpr ⟨dx,Or.inl rfl⟩,?_,?_⟩
  · rintro l ⟨j,jx,_,lp⟩
    exact Finset.mem_biUnion.mpr ⟨j,jx,lp⟩
  · intro i ix
    have sum := Finset.card_sdiff_add_card_eq_card (own i ix).1
    have lo := (own i ix).2
    change (Q i).card + _ = _ at sum
    have sub : (N i).filter (fun l => ¬(l ∈ T ↔ i ∈ R)) ⊆
        (Q i).filter (fun l => ¬(l ∈ T ↔ i ∈ R)) := by
      intro l hl
      obtain ⟨ln,ne⟩ := Finset.mem_filter.mp hl
      exact Finset.mem_filter.mpr ⟨Finset.mem_sdiff.mpr ⟨ln,fun lp => ne (same ix lp)⟩,ne⟩
    have er : ImmuneOne2092.errors N R T i = ((N i).filter (fun l => ¬(l ∈ T ↔ i ∈ R))).card := by
      unfold ImmuneOne2092.errors
      apply congrArg Finset.card
      ext l
      simp only [Finset.mem_filter]
    rw [er]
    suffices bound : ((Q i).filter (fun l => ¬(l ∈ T ↔ i ∈ R))).card ≤ (if i=d then 1 else 2) by
      exact (Finset.card_le_card sub).trans bound
    by_cases id : i=d
    · simp only [id,if_true] at lo ⊢
      have le := Finset.card_filter_le (s := Q d) (fun l => ¬(l ∈ T ↔ d ∈ R))
      subst i
      omega
    · simp only [id,if_false] at lo ⊢
      have parts := Finset.card_filter_add_card_filter_not (s := Q i) (p := fun l => l ∈ T)
      by_cases ir : i ∈ R
      · have v := (((fix i).mp ir).2).resolve_left id
        simp only [ir,iff_true]
        omega
      · have v : ¬3 ≤ ((Q i).filter (fun l => l ∈ T)).card :=
          fun k => ir ((fix i).mpr ⟨ix,Or.inr k⟩)
        simpa [ir] using (show ((Q i).filter (fun l => l ∈ T)).card ≤ 2 by omega)

end CriticalWing2092

namespace CriticalWing2092
variable {H L : Type} [DecidableEq H] [DecidableEq L]

def term (C : Finset H) (N : H → Finset L) (a b c d : H) : Prop :=
  ∀ S ⊆ C, 2 ≤ S.card → (∑ i ∈ S, (N i).card) +
    2 * (if a ∈ S ∧ b ∈ S then 1 else 0) +
    2 * (if c ∈ S ∧ d ∈ S then 1 else 0) < (S.biUnion N).card + 5*(S.card-1)

theorem wing_hall (C A : Finset H) (N : H → Finset L) (a b c d : H)
    (sub : A ⊆ C) (aA : a ∈ A) (bA : b ∈ A) (cA : c ∈ A) (dn : d ∉ A)
    (ab : a ≠ b) (critical : (∑ i ∈ A,(N i).card)+3=(A.biUnion N).card+5*(A.card-1))
    (loc : term C N a b c d) (S : Finset H) (ss : S ⊆ C \ A) :
    let k := ∑ i ∈ S, ((N i).card - (if i=d then 1 else 5))
    k ≤ (S.biUnion N).card ∧ k + ((N c).card-1) ≤ (S.biUnion N ∪ N c).card ∧
      k + ((A.biUnion N).card-2) ≤ (S.biUnion N ∪ A.biUnion N).card := by
  classical
  let q (i : H) := (N i).card - (if i=d then 1 else 5)
  let D := S.filter (fun i => 0 < q i)
  have ds : D ⊆ S := Finset.filter_subset _ _
  have dc : D ⊆ C := fun i hi => (Finset.mem_sdiff.mp (ss (ds hi))).1
  have na {i : H} (h : i ∈ D) : i ∉ A := (Finset.mem_sdiff.mp (ss (ds h))).2
  have dis : Disjoint D A := Finset.disjoint_left.mpr (fun _ h => na h)
  have cn : c ∉ D := fun h => na h cA
  have an : a ∉ D := fun h => na h aA
  have eq : (∑ i ∈ D,q i) = ∑ i ∈ S,q i := by
    apply Finset.sum_subset ds
    intro i hi hn
    by_contra! pos
    exact hn (Finset.mem_filter.mpr ⟨hi,Nat.pos_of_ne_zero pos⟩)
  have sum := Finset.sum_congr (s₁ := D) rfl (g := fun i => (N i).card + (if i=d then 4 else 0))
    (fun i hi => (show q i + 5 = (N i).card + (if i=d then 4 else 0) by
      have pos := (Finset.mem_filter.mp hi).2
      by_cases h : i=d <;> simp only [q,h,if_true,if_false] at pos ⊢ <;> omega))
  simp only [Finset.sum_add_distrib,Finset.sum_const,nsmul_eq_mul,Nat.cast_id] at sum
  simp only [Finset.sum_ite_eq'] at sum
  have u : D.biUnion N ⊆ S.biUnion N := by
    intro l hl
    obtain ⟨i,hi,li⟩ := Finset.mem_biUnion.mp hl
    exact Finset.mem_biUnion.mpr ⟨i,ds hi,li⟩
  change (∑ i ∈ S,q i) ≤ _ ∧ (∑ i ∈ S,q i) + _ ≤ _ ∧ (∑ i ∈ S,q i) + _ ≤ _
  rw [← eq]
  have base : (∑ i ∈ D,q i) ≤ (D.biUnion N).card := by
    by_cases few : D.card ≤ 1
    · rcases Nat.le_one_iff_eq_zero_or_eq_one.mp few with z | o
      · simp [Finset.card_eq_zero.mp z]
      · obtain ⟨v,vD⟩ := Finset.card_eq_one.mp o
        simp [vD,q]
    · have h := loc D dc (by omega)
      simp only [an,false_and,cn,if_false,mul_zero,add_zero] at h
      split at sum <;> omega
  refine ⟨base.trans (Finset.card_le_card u),?_,?_⟩
  · apply le_trans _ (Finset.card_le_card (Finset.union_subset_union_left u (t := N c)))
    by_cases em : D = ∅
    · simp [em]
    by_cases nc : (N c).card = 0
    · simp only [nc,Nat.zero_sub,add_zero]
      exact base.trans (Finset.card_le_card Finset.subset_union_left)
    have many : 2 ≤ (insert c D).card := by
      rw [Finset.card_insert_of_notMem cn]
      have := Finset.card_pos.mpr (Finset.nonempty_iff_ne_empty.mpr em)
      omega
    have h := loc (insert c D) (Finset.insert_subset (sub cA) dc) many
    rw [Finset.sum_insert cn,Finset.biUnion_insert,Finset.card_insert_of_notMem cn] at h
    have ndc : d ≠ c := fun e => dn (e ▸ cA)
    simp only [Finset.mem_insert,eq_self_iff_true,true_or,true_and,ndc,false_or] at h
    rw [Finset.union_comm (D.biUnion N)]
    by_cases hd : d ∈ D <;> simp only [hd,if_true,if_false] at h sum <;> omega
  · apply le_trans _ (Finset.card_le_card (Finset.union_subset_union_left u (t := A.biUnion N)))
    by_cases sz : (A.biUnion N).card < 2
    · have z : (A.biUnion N).card-2=0 := by omega
      rw [z,add_zero]; exact base.trans (Finset.card_le_card Finset.subset_union_left)
    have many : 2 ≤ A.card := by
      by_contra! h
      exact ab (Finset.card_le_one.mp (by omega : A.card ≤ 1) _ aA _ bA)
    have h := loc (D ∪ A) (Finset.union_subset dc sub)
      (many.trans (Finset.card_le_card Finset.subset_union_right))
    rw [Finset.sum_union dis,Finset.union_biUnion,Finset.card_union_of_disjoint dis] at h
    simp only [Finset.mem_union,aA,bA,cA,dn,or_true,or_false,true_and,if_true] at h
    by_cases hd : d ∈ D <;> simp only [hd,if_true,if_false] at h sum <;> omega

end CriticalWing2092

namespace CriticalWing2092
variable {H L : Type} [DecidableEq H] [DecidableEq L]

theorem nested_reserve (X : Finset H) (N : H → Finset L) (q : H → ℕ) (c t : H)
    (cx : c ∉ X) (tx : t ∉ X) (ct : c ≠ t) (K U : Finset L) (ku : K ⊆ U)
    (hall : ∀ S ⊆ X, let k := ∑ i ∈ S, q i
      k ≤ (S.biUnion N).card ∧ k+(K.card-1) ≤ (S.biUnion N ∪ K).card ∧
        k+(U.card-2) ≤ (S.biUnion N ∪ U).card) :
    ∃ P : H → Finset L, (∀ i ∈ X, P i ⊆ N i ∧ (P i).card=q i) ∧
      (∀ i ∈ X, ∀ j ∈ X, i ≠ j → Disjoint (P i) (P j)) ∧
      (K ∩ X.biUnion P).card ≤ 1 ∧ (U ∩ X.biUnion P).card ≤ 2 := by
  classical
  let Y := insert c (insert t X)
  let M i := if i=c then K else if i=t then U else N i
  let z i := if i=c then K.card-1 else if i=t then U.card-2-(K.card-1) else q i
  have xc {i : H} (h : i ∈ X) : i ≠ c := fun e => cx (e ▸ h)
  have xt {i : H} (h : i ∈ X) : i ≠ t := fun e => tx (e ▸ h)
  have xy : X ⊆ Y := fun i hi => Finset.mem_insert_of_mem (Finset.mem_insert_of_mem hi)
  have cond (S : Finset H) (sy : S ⊆ Y) : (∑ i ∈ S,z i) ≤ (S.biUnion M).card := by
    let D := S ∩ X
    have ds : D ⊆ S := Finset.inter_subset_left
    have dx : D ⊆ X := Finset.inter_subset_right
    have cd : c ∉ D := fun h => cx (dx h)
    have td : t ∉ D := fun h => tx (dx h)
    obtain ⟨h0,h1,h2⟩ := hall D dx
    have sm : (∑ i ∈ D,z i) = ∑ i ∈ D,q i := by
      apply Finset.sum_congr rfl; intro i hi; simp [z,xc (dx hi),xt (dx hi)]
    have un : D.biUnion M = D.biUnion N := by
      apply Finset.biUnion_congr rfl; intro i hi; simp [M,xc (dx hi),xt (dx hi)]
    have parts (i : H) (hi : i ∈ S) : i=c ∨ i=t ∨ i ∈ D := by
      have := sy hi
      simp only [Y,Finset.mem_insert] at this
      exact this.imp_right (fun h => h.imp_right (fun ix => Finset.mem_inter.mpr ⟨hi,ix⟩))
    by_cases cs : c ∈ S <;> by_cases ts : t ∈ S
    · have e : S = insert c (insert t D) := by ext i; simpa using
          (show i ∈ S ↔ i=c ∨ i=t ∨ i ∈ D from ⟨parts i,by rintro (rfl|rfl|h); exact cs; exact ts; exact ds h⟩)
      have ci : c ∉ insert t D := by simp [ct,cd]
      rw [e,Finset.sum_insert ci,Finset.sum_insert td,sm,Finset.biUnion_insert,Finset.biUnion_insert,un]
      simp only [z,M,if_true,ct.symm,if_false]
      have e' : K ∪ (U ∪ D.biUnion N)=D.biUnion N ∪ U := by
        ext l; simp only [Finset.mem_union]; constructor
        · rintro (k|u|d); exact Or.inr (ku k); exact Or.inr u; exact Or.inl d
        · rintro (d|u); exact Or.inr (Or.inr d); exact Or.inr (Or.inl u)
      rw [e']
      have le := Finset.card_le_card (Finset.union_subset_union (Finset.Subset.refl (D.biUnion N)) ku)
      omega
    · have e : S = insert c D := by
        ext i; constructor
        · intro hi; rcases parts i hi with rfl | rfl | h
          · simp
          · exact (ts hi).elim
          · exact Finset.mem_insert_of_mem h
        · intro hi; exact (Finset.mem_insert.mp hi).elim (fun eq => eq ▸ cs) (fun h => ds h)
      rw [e,Finset.sum_insert cd,sm,Finset.biUnion_insert,un]
      simpa [z,M,Finset.union_comm,add_comm] using h1
    · have e : S = insert t D := by
        ext i; constructor
        · intro hi; rcases parts i hi with rfl | rfl | h
          · exact (cs hi).elim
          · simp
          · exact Finset.mem_insert_of_mem h
        · intro hi; exact (Finset.mem_insert.mp hi).elim (fun eq => eq ▸ ts) (fun h => ds h)
      rw [e,Finset.sum_insert td,sm,Finset.biUnion_insert,un]
      simp only [z,M,ct.symm,if_false,if_true]
      rw [Finset.union_comm U]
      omega
    · have e : S=D := Finset.Subset.antisymm (fun i hi => by
        rcases parts i hi with rfl | rfl | h; exact (cs hi).elim; exact (ts hi).elim; exact h) ds
      rwa [e,sm,un]
  obtain ⟨P,own,dis⟩ := ImmuneReserve2092.reserve Y M z cond
  have cy : c ∈ Y := Finset.mem_insert_self _ _
  have ty : t ∈ Y := Finset.mem_insert_of_mem (Finset.mem_insert_self _ _)
  obtain ⟨csub,cnum⟩ := own c cy
  obtain ⟨tsub,tnum⟩ := own t ty
  simp only [M,z,ct.symm,if_false,if_true] at csub cnum tsub tnum
  have excl {i : H} (iy : i ∈ Y) (ix : i ∉ X) : Disjoint (X.biUnion P) (P i) := by
    apply Finset.disjoint_left.mpr
    intro l hl lp
    obtain ⟨j,jx,lj⟩ := Finset.mem_biUnion.mp hl
    exact Finset.disjoint_left.mp (dis j (xy jx) i iy (fun e => ix (e ▸ jx))) lj lp
  have cfree := excl cy cx
  have tfree := excl ty tx
  refine ⟨P,fun i hi => ?_,fun i hi j hj ne => dis i (xy hi) j (xy hj) ne,?_,?_⟩
  · simpa [M,z,xc hi,xt hi] using own i (xy hi)
  · have inc : K ∩ X.biUnion P ⊆ K \ P c := by
      intro l hl; obtain ⟨k,x⟩ := Finset.mem_inter.mp hl
      exact Finset.mem_sdiff.mpr ⟨k,Finset.disjoint_left.mp cfree x⟩
    have := Finset.card_le_card inc
    have := Finset.card_sdiff_add_card_eq_card csub
    omega
  · have both : P c ∪ P t ⊆ U := Finset.union_subset (csub.trans ku) tsub
    have count := Finset.card_union_of_disjoint (dis c cy t ty ct)
    have inc : U ∩ X.biUnion P ⊆ U \ (P c ∪ P t) := by
      intro l hl; obtain ⟨u,x⟩ := Finset.mem_inter.mp hl
      exact Finset.mem_sdiff.mpr ⟨u,fun h => (Finset.mem_union.mp h).elim
        (Finset.disjoint_left.mp cfree x) (Finset.disjoint_left.mp tfree x)⟩
    have := Finset.card_le_card inc
    have := Finset.card_sdiff_add_card_eq_card both
    omega

end CriticalWing2092

namespace CriticalWing2092
variable {H L : Type} [DecidableEq H] [DecidableEq L]

def feasible (C : Finset H) (N : H → Finset L) (a b c d : H) : Prop :=
  ∃ (R : Set H) (T : Set L), (∃ i ∈ C, i ∈ R) ∧ (∃ i ∈ C, i ∉ R) ∧ ∀ i ∈ C,
    ImmuneOne2092.errors N R T i + ImmuneOne2092.penalty R a b i + ImmuneOne2092.penalty R c d i ≤ 2

theorem critical_side (C A : Finset H) (N : H → Finset L) (a b c d : H)
    (sub : A ⊆ C) (aA : a ∈ A) (bA : b ∈ A) (cA : c ∈ A) (dn : d ∉ A) (dc : d ∈ C)
    (ab : a ≠ b) (critical : (∑ i ∈ A,(N i).card)+3=(A.biUnion N).card+5*(A.card-1))
    (loc : term C N a b c d) : feasible C N a b c d := by
  classical
  let X := C \ A
  have dx : d ∈ X := Finset.mem_sdiff.mpr ⟨dc,dn⟩
  have nx {i : H} (ia : i ∈ A) : i ∉ X := fun h => (Finset.mem_sdiff.mp h).2 ia
  obtain ⟨t,ta,ct⟩ : ∃ t ∈ A, c ≠ t := by
    by_cases eq : c=a
    · exact ⟨b,bA,eq ▸ ab⟩
    · exact ⟨a,aA,eq⟩
  have inside (i : H) (ia : i ∈ A) : N i ⊆ A.biUnion N :=
    fun l hl => Finset.mem_biUnion.mpr ⟨i,ia,hl⟩
  obtain ⟨P,own,dis,small,wide⟩ := nested_reserve X N (fun i => (N i).card - (if i=d then 1 else 5))
    c t (nx cA) (nx ta) ct (N c) (A.biUnion N) (inside c cA)
    (wing_hall C A N a b c d sub aA bA cA dn ab critical loc)
  obtain ⟨R,T,rx,dr,tr,cap⟩ := outside_paint X N P d dx
    (fun i ix => ⟨(own i ix).1,(own i ix).2.ge⟩) dis
  have neg {i : H} (ia : i ∈ A) : i ∉ R := fun ir => nx ia (rx ir)
  have blue (i : H) (ia : i ∈ A) : (N i).filter (fun l => ¬(l ∈ T ↔ i ∈ R)) ⊆
      N i ∩ X.biUnion P := by
    intro l hl
    obtain ⟨li,err⟩ := Finset.mem_filter.mp hl
    have lt : l ∈ T := by simpa [neg ia] using err
    exact Finset.mem_inter.mpr ⟨li,tr lt⟩
  have err (i : H) (ia : i ∈ A) :
      ImmuneOne2092.errors N R T i ≤ (N i ∩ X.biUnion P).card := by
    unfold ImmuneOne2092.errors
    convert Finset.card_le_card (blue i ia) using 3 <;> apply Subsingleton.elim
  refine ⟨R,T,⟨d,dc,dr⟩,⟨c,sub cA,neg cA⟩,?_⟩
  intro i ic
  have first : ImmuneOne2092.penalty R a b i=0 := by simp [ImmuneOne2092.penalty,neg aA,neg bA]
  rw [first,add_zero]
  by_cases ia : i ∈ A
  · have id : i ≠ d := fun eq => dn (eq ▸ ia)
    by_cases eq : i=c
    · subst i
      have e := (err c cA).trans small
      simp [ImmuneOne2092.penalty,neg cA,dr]; omega
    · have e := (err i ia).trans ((Finset.card_le_card
          (Finset.inter_subset_inter (inside i ia) (Finset.Subset.refl (X.biUnion P)))).trans wide)
      simpa [ImmuneOne2092.penalty,eq,id] using e
  · have ix : i ∈ X := Finset.mem_sdiff.mpr ⟨ic,ia⟩
    have eq : i ≠ c := fun e => ia (e ▸ cA)
    have e := cap i ix
    by_cases id : i=d <;> simp [ImmuneOne2092.penalty,eq,id,neg cA,dr] at e ⊢ <;> omega

theorem oriented (C A : Finset H) (N : H → Finset L) (a b c d : H)
    (sub : A ⊆ C) (aA : a ∈ A) (bA : b ∈ A) (cc : c ∈ C) (dc : d ∈ C)
    (ab : a ≠ b) (split : (c ∈ A ∧ d ∉ A) ∨ (d ∈ A ∧ c ∉ A))
    (critical : (∑ i ∈ A,(N i).card)+3=(A.biUnion N).card+5*(A.card-1))
    (loc : term C N a b c d) : feasible C N a b c d := by
  rcases split with h|h
  · exact critical_side C A N a b c d sub aA bA h.1 h.2 dc ab critical loc
  · have swapped : term C N a b d c := by simpa [term,and_comm] using loc
    obtain ⟨R,T,red,blue,ok⟩ := critical_side C A N a b d c sub aA bA h.1 h.2 cc ab critical swapped
    refine ⟨R,T,red,blue,?_⟩
    intro i ic
    simpa [ImmuneOne2092.penalty,or_comm,iff_comm] using ok i ic

end CriticalWing2092
end

open scoped Classical in
theorem two_direct_one_critical_side_has_coloring {H L : Type} [DecidableEq H] [DecidableEq L]
    (C A : Finset H) (N : H → Finset L) (a b c d : H)
    (sub : A ⊆ C) (aA : a ∈ A) (bA : b ∈ A) (cc : c ∈ C) (dc : d ∈ C)
    (ab : a ≠ b) (split : (c ∈ A ∧ d ∉ A) ∨ (d ∈ A ∧ c ∉ A))
    (critical : (∑ i ∈ A, (N i).card)+3=(A.biUnion N).card+5*(A.card-1))
    (terminal : ∀ S ⊆ C, 2 ≤ S.card → (∑ i ∈ S, (N i).card) +
      2*(if a ∈ S ∧ b ∈ S then 1 else 0) + 2*(if c ∈ S ∧ d ∈ S then 1 else 0) <
      (S.biUnion N).card + 5*(S.card-1)) :
    ∃ (R : Set H) (T : Set L), (∃ i ∈ C, i ∈ R) ∧ (∃ i ∈ C, i ∉ R) ∧ ∀ i ∈ C,
      ImmuneOne2092.errors N R T i + ImmuneOne2092.penalty R a b i + ImmuneOne2092.penalty R c d i ≤ 2 := by
  exact CriticalWing2092.oriented C A N a b c d sub aA bA cc dc ab split critical terminal
