import AFTD.Prelude
import AFTD.Kb.GameTheoryEconomics.MmsSelfDual
import AFTD.Kb.GameTheoryEconomics.MmsSelfDualLocal

/-!
# mms_private_reserve

Topic: fair_division   Node: 822e15286525

Provenance: original. Related work: OP-4106, session 6 on subadditive_half_mms. Experiment 76702, state/campaigns/subadditive_half_mms/private.md. Compare arXiv:2612.31277 §4 and arXiv:2506.20317 Theorem 11.

On a type of goods with decidable equality, let ι and E be finite types with decidable equality with |ι|<|E|. Each i in ι has one finite class C i of goods with a monotone self-dual winning predicate W i and a winning subset P i disjoint from all other classes. No good is in three distinct classes. Then for any family D of pairwise disjoint finite sets indexed by E, there is an index j in E and two allocations S and T of finite sets to all i in ι. All recipients win in both allocations, in each allocation the sets are pairwise disjoint, and the two occupied unions have disjoint intersections with D j.
-/

set_option maxHeartbeats 3000000
set_option maxRecDepth 20000

namespace MmsPrivate
open Finset
open scoped Classical
noncomputable section
variable {ι E α : Type} [DecidableEq ι] [DecidableEq E] [DecidableEq α]
variable {C P : ι → Finset α} {W : ι → Finset α → Prop} {D : E → Finset α}

structure Trial (C : ι → Finset α) (W : ι → Finset α → Prop) (D : E → Finset α)
    (L K : Finset ι) (A : ι → Finset α) (p : ι → E) : Prop where
  sub : K ⊆ L
  inside : ∀ i ∈ K, A i ⊆ C i
  apart : Set.Pairwise (↑K) fun i l => Disjoint (A i) (A l)
  many : ∀ i ∈ K, ∀ j ∉ (L \ K).image p, W i (A i \ D j)
  inj : Set.InjOn p (↑(L \ K))
  once : ∀ i ∈ L \ K, W i (C i ∩ (K.biUnion C ∪ D (p i)))

lemma trial [Nonempty E] (dual : ∀ i, mms_self_dual (C i) (W i))
    (D : E → Finset α) (L : Finset ι) :
    ∃ K A p, Trial C W D L K A p := by
  induction L using Finset.induction_on with
  | empty =>
    exact ⟨∅,fun _ => ∅,fun _ => Classical.arbitrary _,by constructor <;> simp⟩
  | @insert i L ni ih =>
    obtain ⟨K,A,p,h⟩ := ih
    let R := K.biUnion C
    have nk : i ∉ K := fun a => ni (h.sub a)
    have ne (l) (m : l ∈ L) : l ≠ i := fun e => ni (e ▸ m)
    by_cases s : ∀ j ∉ (L \ K).image p, W i ((C i \ R) \ D j)
    · let B := Function.update A i (C i \ R)
      have bi : B i = C i \ R := Function.update_self ..
      have eq (l) (m : l ∈ K) : B l = A l :=
        Function.update_of_ne (ne _ (h.sub m)) _ _
      have rem : insert i L \ insert i K = L \ K := by
        ext l
        by_cases e : l=i <;> simp [e,ni]
      refine ⟨insert i K,B,p,insert_subset_insert _ h.sub,?_,?_,?_,?_,?_⟩
      · intro l m
        rcases mem_insert.mp m with e|e
        · rw [e,bi]
          exact sdiff_subset
        rw [eq l e]
        exact h.inside _ e
      · have sep (l) (m : l ∈ K) : Disjoint (B i) (B l) := by
          rw [bi,eq _ m]
          exact Disjoint.mono_right ((h.inside l m).trans (subset_biUnion_of_mem C m))
            sdiff_disjoint
        intro a u b v ab
        rcases mem_insert.mp u with rfl|x <;> rcases mem_insert.mp v with rfl|y
        · exact (ab rfl).elim
        · exact sep _ y
        · exact (sep _ x).symm
        rw [eq _ x,eq _ y]
        exact h.apart x y ab
      · rw [rem]
        intro l m
        rcases mem_insert.mp m with rfl|x
        · rwa [bi]
        rw [eq _ x]
        exact h.many _ x
      · rw [rem]
        exact h.inj
      rw [rem]
      intro l m
      exact (dual l).1 _ _ (inter_subset_inter Subset.rfl
        (union_subset_union (biUnion_subset_biUnion_of_subset_left C (subset_insert i K)) Subset.rfl))
        (h.once _ m)
    push Not at s
    obtain ⟨j,out,fail⟩ := s
    let q := Function.update p i j
    have qi : q i = j := Function.update_self ..
    have eq (l) (m : l ∈ L \ K) : q l = p l :=
      Function.update_of_ne (ne _ (mem_sdiff.mp m).1) _ _
    have rem : insert i L \ K = insert i (L \ K) := by
      ext l
      by_cases e : l=i <;> simp [e,nk]
    refine ⟨K,A,q,h.sub.trans (subset_insert _ _),h.inside,h.apart,?_,?_,?_⟩
    · rw [rem]
      intro l m z nz
      apply h.many l m z
      intro a
      obtain ⟨u,b,rfl⟩ := mem_image.mp a
      exact nz (mem_image.mpr ⟨u,mem_insert_of_mem b,eq u b⟩)
    · rw [rem]
      have dif (l) (m : l ∈ L \ K) : q i ≠ q l := by
        rw [qi,eq _ m]
        exact fun e => out (mem_image.mpr ⟨l,m,e.symm⟩)
      intro a u b v e
      rcases mem_insert.mp u with rfl|x <;> rcases mem_insert.mp v with rfl|y
      · rfl
      · exact (dif _ y e).elim
      · exact (dif _ x e.symm).elim
      rw [eq _ x,eq _ y] at e
      exact h.inj x y e
    rw [rem]
    intro l m
    rcases mem_insert.mp m with rfl|x
    · rw [qi,mms_self_dual_local (dual _),(dual _).2]
      rw [sdiff_sdiff] at fail
      exact fail
    rw [eq _ x]
    exact h.once _ x
end
end MmsPrivate

namespace MmsPrivate
open Finset
open scoped Classical
noncomputable section
variable {ι E α : Type} [DecidableEq ι] [DecidableEq E] [DecidableEq α]
variable {C P : ι → Finset α} {W : ι → Finset α → Prop} {D : E → Finset α}

def light (C : ι → Finset α) :=
  ∀ a b c, a ≠ b → a ≠ c → b ≠ c → ∀ z ∈ C a, z ∈ C b → z ∉ C c

variable [Fintype ι] {K : Finset ι} {A : ι → Finset α} {p : ι → E}

lemma clean (h : Trial C W D univ K A p) (sparse : light C)
    (dis : Pairwise fun i j => Disjoint (D i) (D j))
    (i l : ι) (ni : i ∉ K) (nl : l ∉ K) (il : i ≠ l) :
    Disjoint (C i ∩ (K.biUnion C ∪ D (p i))) (C l ∩ (K.biUnion C ∪ D (p l))) := by
  have ne : p i ≠ p l := fun e => il (h.inj (mem_sdiff.mpr ⟨mem_univ _,ni⟩)
    (mem_sdiff.mpr ⟨mem_univ _,nl⟩) e)
  apply disjoint_left.mpr
  intro z u v
  obtain ⟨a,b⟩ := mem_inter.mp u
  obtain ⟨c,d⟩ := mem_inter.mp v
  have miss : z ∉ K.biUnion C := by
    intro m
    obtain ⟨k,s,w⟩ := mem_biUnion.mp m
    exact sparse _ _ _ il (by rintro rfl; contradiction) (by rintro rfl; contradiction) z a c w
  exact disjoint_left.mp (dis ne) ((mem_union.mp b).resolve_left miss)
    ((mem_union.mp d).resolve_left miss)

lemma realize (h : Trial C W D univ K A p) (sparse : light C)
    (dis : Pairwise fun i j => Disjoint (D i) (D j))
    (sub : ∀ i, P i ⊆ C i) (win : ∀ i, W i (P i))
    (sep : Pairwise fun i j => Disjoint (P i) (C j))
    (j : E) (out : j ∉ (univ \ K).image p) :
    ∃ S T : ι → Finset α, (∀ i, W i (S i) ∧ W i (T i)) ∧
      (Pairwise fun i l => Disjoint (S i) (S l)) ∧
      (Pairwise fun i l => Disjoint (T i) (T l)) ∧
      Disjoint ((univ.biUnion S) ∩ D j) (univ.biUnion T) := by
  let S (i) := if i ∈ K then A i \ D j else P i
  let T (i) := if i ∈ K then P i else C i ∩ (K.biUnion C ∪ D (p i))
  have s (i) : S i ⊆ C i := by
    unfold S
    split
    · exact sdiff_subset.trans (h.inside _ ‹i ∈ K›)
    exact sub _
  have t (i) : T i ⊆ C i := by
    unfold T
    split
    · exact sub _
    exact inter_subset_left
  refine ⟨S,T,?_,?_,?_,?_⟩
  · intro i
    by_cases a : i ∈ K
    · simpa only [S,T,if_pos a] using And.intro (h.many i a j out) (win i)
    simpa only [S,T,if_neg a] using And.intro (win i)
      (h.once i (mem_sdiff.mpr ⟨mem_univ _,a⟩))
  · intro i l ne
    by_cases a : i ∈ K
    · by_cases b : l ∈ K
      · simp only [S,if_pos a,if_pos b]
        exact (h.apart a b ne).mono sdiff_subset sdiff_subset
      rw [show S l = P l from if_neg b]
      exact (sep ne.symm).symm.mono_left (s _)
    rw [show S i = P i from if_neg a]
    exact (sep ne).mono_right (s _)
  · intro i l ne
    by_cases a : i ∈ K
    · rw [show T i = P i from if_pos a]
      exact (sep ne).mono_right (t _)
    by_cases b : l ∈ K
    · rw [show T l = P l from if_pos b]
      exact (sep ne.symm).symm.mono_left (t _)
    simpa only [T,if_neg a,if_neg b] using clean h sparse dis i l a b ne
  apply disjoint_left.mpr
  intro z u v
  obtain ⟨m,d⟩ := mem_inter.mp u
  obtain ⟨i,_,a⟩ := mem_biUnion.mp m
  obtain ⟨l,_,b⟩ := mem_biUnion.mp v
  by_cases r : i ∈ K
  · rw [show S i = A i \ D j from if_pos r] at a
    exact (mem_sdiff.mp a).2 d
  rw [show S i = P i from if_neg r] at a
  by_cases e : i = l
  · subst l
    rw [show T i = _ from if_neg r] at b
    rcases mem_union.mp (mem_inter.mp b).2 with c|c
    · obtain ⟨k,g,w⟩ := mem_biUnion.mp c
      exact disjoint_left.mp (sep (show i ≠ k from by rintro rfl; contradiction)) a w
    have ne : p i ≠ j := fun q => out (mem_image.mpr ⟨i,mem_sdiff.mpr ⟨mem_univ _,r⟩,q⟩)
    exact disjoint_left.mp (dis ne) c d
  exact disjoint_left.mp (sep e) a (t _ b)
end
end MmsPrivate

open Finset MmsPrivate

theorem mms_private_reserve {ι E α : Type} [DecidableEq ι] [DecidableEq E] [DecidableEq α]
    [Fintype ι] [Fintype E] (C P : ι → Finset α) (W : ι → Finset α → Prop)
    (D : E → Finset α) :
    Fintype.card ι < Fintype.card E →
    (∀ i, mms_self_dual (C i) (W i)) →
    (∀ i, P i ⊆ C i) → (∀ i, W i (P i)) →
    (Pairwise fun i j => Disjoint (P i) (C j)) →
    (∀ a b c, a ≠ b → a ≠ c → b ≠ c → ∀ z ∈ C a, z ∈ C b → z ∉ C c) →
    (Pairwise fun i j => Disjoint (D i) (D j)) →
    ∃ (j : E) (S T : ι → Finset α), (∀ i, W i (S i) ∧ W i (T i)) ∧
      (Pairwise fun i l => Disjoint (S i) (S l)) ∧
      (Pairwise fun i l => Disjoint (T i) (T l)) ∧
      Disjoint ((Finset.univ.biUnion S) ∩ D j) (Finset.univ.biUnion T) := by
  intro size dual sub win sep sparse dis
  letI := Fintype.card_pos_iff.mp (Nat.zero_lt_of_lt size)
  obtain ⟨K,A,p,h⟩ := MmsPrivate.trial dual D univ
  have lt : ((univ \ K).image p).card < (univ : Finset E).card :=
    card_image_le.trans_lt ((card_le_card sdiff_subset).trans_lt (by simpa))
  obtain ⟨j,_,out⟩ := not_subset.mp (show ¬(univ : Finset E) ⊆ (univ \ K).image p
    from fun g => lt.not_ge (card_le_card g))
  exact ⟨j,MmsPrivate.realize h sparse dis sub win sep j out⟩
