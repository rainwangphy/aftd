import AFTD.Prelude
import AFTD.Kb.GameTheoryEconomics.MmsAdjacentPrivateReserve
import AFTD.Kb.GameTheoryEconomics.MmsSelfDual
import AFTD.Kb.GameTheoryEconomics.MmsSelfDualLocal

/-!
# mms_two_private_center

Topic: fair_division   Node: a8fb9b52720c

Provenance: original. Related work: OP-4106, IN-2706, seventh session on subadditive_half_mms. See state/campaigns/subadditive_half_mms/session7.md. The general question is in arXiv:2612.31277 §4. Compare the four-agent theorem of arXiv:2502.05141 and mms_three_label_reserve.

Let A, B, C be finite subsets of a type with decidable equality, with monotone self-dual predicates X, Y, Z respectively. X wins on A outside both B and C, and Y wins on B outside C and A. Z wins on C outside A and on C outside B. Four pairwise disjoint finite test sets D_i block the triple, meaning that for any two triples of pairwise disjoint sets winning respectively for X,Y,Z, the two occupied unions meet on every D_i. Then there is a monotone self-dual predicate V on A∩B∩C. For each subset H of that intersection winning for V, for every i where Y loses on D_i, X wins on H union (D_i minus B), and for every i where X loses on D_i, Y wins on H union (D_i minus A).
-/

namespace MmsCycle
open Finset MmsAnchor
open scoped Classical
noncomputable section
variable {α : Type} [DecidableEq α]
variable {x y z u : Player α} {D E : Fin 4 → Finset α} {A B H K G : Finset α} {i j k : Fin 4}

structure Held (x y z : Player α) (D : Fin 4 → Finset α) : Prop where
  px : x.W (own x y z)
  py : y.W (own y z x)
  zx : z.W (z.C \ x.C)
  zy : z.W (z.C \ y.C)
  dis : Pairwise fun i j => Disjoint (D i) (D j)
  meet : ∀ j S T U L M N, pack x y z S T U → pack x y z L M N →
    ¬ Disjoint ((S ∪ T ∪ U) ∩ D j) (L ∪ M ∪ N)

lemma Held.flip (h : Held x y z D) : Held y x z D := by
  refine ⟨?_,?_,h.zy,h.zx,h.dis,?_⟩
  · simpa only [own,union_comm] using h.py
  · simpa only [own,union_comm] using h.px
  rintro j S T U L M N ⟨a,b,c,g,i,l⟩ ⟨e,t,m,p,q,r⟩ v
  apply h.meet j T S U M L N ⟨b,a,c,g.symm,l.symm,i.symm⟩ ⟨t,e,m,p.symm,r.symm,q.symm⟩
  rwa [union_comm T S,union_comm M L]

lemma Held.cut (h : Held x y z D) (a : ¬ y.W (D i)) (H : Finset α) :
    x.W (H ∪ (D i \ y.C)) ∨ z.W ((x.C \ H) ∪ (D i \ y.C)) := by
  by_contra! bad
  have v := not_not.mp (mt (x.dual.2 _).mpr bad.1)
  have w := not_not.mp (mt (z.dual.2 _).mpr bad.2)
  have t := not_not.mp (mt (y.dual.2 _).mpr a)
  apply h.meet i _ _ _ _ _ _ ⟨v,h.py,w,?_,?_,?_⟩ ⟨h.px,t,h.zy,?_,?_,?_⟩
  all_goals
    simp only [own, disjoint_left,mem_inter,mem_union,mem_sdiff]
    grind

def flag (x y : Player α) (D : Fin 4 → Finset α) (H : Finset α) :=
  ∃ i, x.W (H ∪ (D i \ y.C))

lemma Held.either (h : Held x y z D) (a : ¬ y.W (D i)) (b : ¬ x.W (D j))
    (e : i ≠ j) (H : Finset α) :
    x.W (H ∪ (D i \ y.C)) ∨ y.W ((center x y z \ H) ∪ (D j \ x.C)) := by
  by_contra! bad
  have p := (h.cut a H).resolve_left bad.1
  have q := (h.flip.cut b (center x y z \ H)).resolve_left bad.2
  have d := h.dis e
  apply clash z ((mms_self_dual_local z.dual _).mpr p) q
  simp only [center,disjoint_left,mem_inter,mem_union,mem_sdiff] at d ⊢
  grind

lemma Held.pass (h : Held x y z D) (s : H ⊆ center x y z)
    (p : flag x y D H) (j : Fin 4) (b : ¬ x.W (D j)) :
    y.W (H ∪ (D j \ x.C)) := by
  obtain ⟨i,r⟩ := p
  obtain ⟨k,ki,kj,a⟩ := two_safe y h.dis i j
  have d := h.dis ki
  have q := h.either a b kj (center x y z \ H)
  refine y.dual.1 _ _ ?_ (q.resolve_left fun m => clash x m r ?_)
  all_goals
    simp only [center,subset_iff,disjoint_left,mem_inter,mem_union,mem_sdiff] at d s ⊢
    grind

lemma Held.push (h : Held x y z D) (s : H ⊆ center x y z)
    (p : flag x y D H) : flag y x D H := by
  obtain ⟨j,_,_,a⟩ := two_safe x h.dis 0 0
  exact ⟨j,h.pass s p j a⟩

lemma Held.split (h : Held x y z D) (H : Finset α) :
    flag x y D (center x y z ∩ H) ∨ flag x y D (center x y z \ H) := by
  obtain ⟨i,_,_,a⟩ := two_safe y h.dis 0 0
  obtain ⟨j,ji,_,b⟩ := two_safe x h.dis i i
  rcases h.either a b ji.symm (center x y z ∩ H) with r|r
  · exact Or.inl ⟨i,r⟩
  right
  apply h.flip.push
  · simp only [center,subset_iff,mem_inter,mem_sdiff]
    grind
  exact ⟨j,y.dual.1 _ _ (by simp only [subset_iff,mem_sdiff,mem_union,mem_inter]; grind) r⟩

lemma Held.coherent (h : Held x y z D) (s : H ⊆ center x y z)
    (t : K ⊆ center x y z) (p : flag x y D H) (q : flag x y D K)
    (d : Disjoint H K) : False := by
  obtain ⟨i,r⟩ := p
  obtain ⟨j,ji,_,a⟩ := two_safe y h.dis i i
  have f : K ⊆ center y x z := by simpa only [center, inter_comm x.C y.C] using t
  have v := h.flip.pass f (h.push t q) j a
  have e := h.dis ji
  apply clash x v r
  simp only [center,subset_iff,disjoint_left,mem_inter,mem_union,mem_sdiff] at d e s t ⊢
  grind
lemma Held.project (h : Held x y z D) :
    mms_self_dual (center x y z) (fun H => flag x y D (center x y z ∩ H)) := by
  constructor
  · rintro S T d ⟨i,p⟩
    refine ⟨i,x.dual.1 _ _ ?_ p⟩
    simp only [subset_iff,mem_inter,mem_union] at d ⊢
    grind
  intro S
  dsimp only
  rw [show center x y z ∩ (center x y z \ S) = center x y z \ S by
    exact inter_eq_right.mpr sdiff_subset]
  constructor
  · intro p q
    apply h.coherent inter_subset_left sdiff_subset p q
    simp only [disjoint_left,mem_inter,mem_sdiff]
    grind
  exact (h.split S).resolve_right

lemma Held.witness (h : Held x y z D) (s : H ⊆ center x y z) (a : flag x y D H) :
    (∀ i, ¬ y.W (D i) → x.W (H ∪ (D i \ y.C))) ∧
    (∀ i, ¬ x.W (D i) → y.W (H ∪ (D i \ x.C))) := by
  have t : H ⊆ center y x z := by simpa only [center,inter_comm x.C y.C] using s
  exact ⟨h.flip.pass t (h.push s a),h.pass s a⟩

end
end MmsCycle


open MmsAnchor MmsCycle

theorem mms_two_private_center {α : Type} [DecidableEq α]
    (A B C : Finset α) (X Y Z : Finset α → Prop) (D : Fin 4 → Finset α) :
    mms_self_dual A X → mms_self_dual B Y → mms_self_dual C Z →
    X (A \ (B ∪ C)) → Y (B \ (C ∪ A)) → Z (C \ A) → Z (C \ B) →
    (Pairwise fun i j => Disjoint (D i) (D j)) →
    (∀ j S T U L M N,
      (X S ∧ Y T ∧ Z U ∧ Disjoint S T ∧ Disjoint T U ∧ Disjoint U S) →
      (X L ∧ Y M ∧ Z N ∧ Disjoint L M ∧ Disjoint M N ∧ Disjoint N L) →
      ¬ Disjoint ((S ∪ T ∪ U) ∩ D j) (L ∪ M ∪ N)) →
    ∃ V : Finset α → Prop, mms_self_dual ((A ∩ B) ∩ C) V ∧
      ∀ H, H ⊆ ((A ∩ B) ∩ C) → V H →
        (∀ i, ¬ Y (D i) → X (H ∪ (D i \ B))) ∧
        (∀ i, ¬ X (D i) → Y (H ∪ (D i \ A))) := by
  intro a b c p q r s d m
  let x : Player α := ⟨A,X,a⟩
  let y : Player α := ⟨B,Y,b⟩
  let z : Player α := ⟨C,Z,c⟩
  have h : Held x y z D := ⟨p,q,r,s,d,m⟩
  refine ⟨_,h.project,fun H e f => h.witness e ?_⟩
  rwa [Finset.inter_eq_right.mpr (show H ⊆ center x y z from e)] at f
