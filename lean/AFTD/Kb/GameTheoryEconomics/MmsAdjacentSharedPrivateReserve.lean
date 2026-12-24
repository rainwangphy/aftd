import AFTD.Prelude
import AFTD.Kb.GameTheoryEconomics.MmsTwoPrivateCenter
import AFTD.Kb.GameTheoryEconomics.MmsAdjacentTwoPrivateReserve
import AFTD.Kb.GameTheoryEconomics.MmsSelfDual
import AFTD.Kb.GameTheoryEconomics.MmsFourTraceCut
import AFTD.Kb.GameTheoryEconomics.MmsAdjacentPrivateReserve
import AFTD.Kb.GameTheoryEconomics.MmsSelfDualLocal

/-!
# mms_adjacent_shared_private_reserve

Topic: fair_division   Node: c25c4f7c08ea

Provenance: helper lemma. Helper for mms_three_label_reserve, OP-4106 IN-2706. See state/campaigns/subadditive_half_mms/session7.md and branches.md. Compare the mixed targets of arXiv:2502.05141 and arXiv:2612.31277 §4.

Given two fixed classes A and B and two disjoint alternatives C₀ and C₁, suppose all four classes have monotone self-dual predicates on a type with decidable equality. In each of the two triples, both fixed classes win off the other two, and the alternative can win outside each fixed class separately. One of the triples works against every row of four pairwise disjoint tests. There are an index and two realizations of the triple, consisting in each case of three disjoint winning sets, such that the common occupation of those two realizations misses that test.
-/

namespace MmsCycle
open Finset MmsAnchor
open scoped Classical
noncomputable section
variable {α : Type} [DecidableEq α]
variable {x y z u : Player α} {D E : Fin 4 → Finset α} {i j : Fin 4}

def shadow (x y z : Player α) (D : Fin 4 → Finset α) (i : Fin 4) :=
  z.C \ (D i ∪ (y.C \ x.C))

lemma Held.shadowWin (h : Held x y z D)
    (a : flag x y D (center x y z \ D i)) :
    z.W (shadow x y z D i) := by
  obtain ⟨k,ki,_,vk⟩ := two_safe y h.dis i i
  obtain ⟨l,li,lk,vl⟩ := two_safe y h.dis i k
  have p := (h.witness sdiff_subset a).1 l vl
  have d := h.dis ki
  have e := h.dis li
  have f := h.dis lk
  have q : ¬ x.W (D i ∪ (D k \ y.C)) := by
    intro r
    apply clash x r p
    simp only [center,disjoint_left,mem_inter,mem_union,mem_sdiff] at d e f ⊢
    grind
  have w := (mms_self_dual_local z.dual _).mpr ((h.cut vk (D i)).resolve_left q)
  apply z.dual.1 _ _ _ w
  simp only [shadow,subset_iff,disjoint_left,mem_inter,mem_union,mem_sdiff] at d ⊢
  grind

def offer (x y z u : Player α) (D : Fin 4 → Finset α) (i j : Fin 4) :=
  (center x y u \ D j) ∪ ((x.C ∩ z.C) \ y.C) ∪ (own x y z ∩ D i)

lemma Held.forceOffer (h : Held x y z D) (g : Held x y u E)
    (s : Disjoint z.C u.C)
    (a : flag x y D (center x y z \ D i))
    (b : flag x y E (center x y u \ D i))
    (c : flag x y E (center x y u \ D j)) :
    x.W (offer x y z u D i j) := by
  by_contra no
  obtain ⟨p,_,_,hp⟩ := two_safe x g.dis 0 0
  obtain ⟨q,qp,_,hq⟩ := two_safe x g.dis p p
  have w := (mms_self_dual_local y.dual _).mpr (g.pass sdiff_subset b p hp)
  have v := (mms_self_dual_local y.dual _).mpr (g.pass sdiff_subset c q hq)
  have l := not_not.mp (mt (x.dual.2 _).mpr no)
  have d := g.dis qp
  refine h.meet i _ _ _ _ _ _ ⟨h.px,w,h.shadowWin a,?_,?_,?_⟩ ⟨l,v,h.zy,?_,?_,?_⟩ ?_
  all_goals
    simp only [own,shadow,offer,center,disjoint_left,mem_inter,mem_union,mem_sdiff] at s d ⊢
    grind

lemma Held.swapFlag (h : Held x y z D) {S : Finset α}
    (a : flag x y D (center x y z \ S)) :
    flag y x D (center y x z \ S) := by
  simpa only [center,inter_comm y.C x.C] using h.push sdiff_subset a

lemma Held.joint (h : Held x y z D) (g : Held x y u E) (t : Fin 4) :
    ∃ i, i ≠ t ∧ flag x y D (center x y z \ D i) ∧ flag x y E (center x y u \ D i) := by
  let v : Player α := ⟨_,_,h.project⟩
  let w : Player α := ⟨_,_,g.project⟩
  obtain ⟨i,it,_,r⟩ := two_safe v h.dis t t
  obtain ⟨j,jt,ji,q⟩ := two_safe v h.dis t i
  by_cases a : w.W (D i)
  · exact ⟨j,jt,(h.split _).resolve_left q,(g.split _).resolve_left
      (fun b => clash w b a (h.dis ji))⟩
  exact ⟨i,it,(h.split _).resolve_left r,(g.split _).resolve_left a⟩

lemma Held.jointFalse (h : Held x y z D) (g : Held x y u E)
    (s : Disjoint z.C u.C) : False := by
  obtain ⟨i,_,a,b⟩ := h.joint g 0
  obtain ⟨j,ji,c,d⟩ := h.joint g i
  have w := h.forceOffer g s a b d
  have v := h.flip.forceOffer g.flip s (h.swapFlag a) (g.swapFlag b) (g.swapFlag d)
  have e := h.dis ji
  refine h.meet j _ _ _ _ _ _ ⟨w,h.py,h.flip.shadowWin (h.swapFlag c),?_,?_,?_⟩
    ⟨h.px,v,h.shadowWin c,?_,?_,?_⟩ ?_
  all_goals
    simp only [own,shadow,offer,center,disjoint_left,mem_inter,mem_union,mem_sdiff] at s e ⊢
    grind

end
end MmsCycle

open MmsAnchor MmsCycle

theorem mms_adjacent_shared_private_reserve {α : Type} [DecidableEq α]
    (A B : Finset α) (C : Bool → Finset α)
    (X Y : Finset α → Prop) (Z : Bool → Finset α → Prop) :
    mms_self_dual A X → mms_self_dual B Y → (∀ t, mms_self_dual (C t) (Z t)) →
    Disjoint (C false) (C true) →
    (∀ t, X (A \ (B ∪ C t))) → (∀ t, Y (B \ (C t ∪ A))) →
    (∀ t, Z t (C t \ A) ∧ Z t (C t \ B)) →
    ∃ t, ∀ D : Fin 4 → Finset α, (Pairwise fun i j => Disjoint (D i) (D j)) →
      ∃ j S T U L M N,
        (X S ∧ Y T ∧ Z t U ∧ Disjoint S T ∧ Disjoint T U ∧ Disjoint U S) ∧
        (X L ∧ Y M ∧ Z t N ∧ Disjoint L M ∧ Disjoint M N ∧ Disjoint N L) ∧
        Disjoint ((S ∪ T ∪ U) ∩ D j) (L ∪ M ∪ N) := by
  intro a b c sep px py w
  let x : Player α := ⟨A,X,a⟩
  let y : Player α := ⟨B,Y,b⟩
  let z (t) : Player α := ⟨C t,Z t,c t⟩
  by_contra bad
  have ex (t) : ∃ D : Fin 4 → Finset α, (Pairwise fun i j => Disjoint (D i) (D j)) ∧
      ∀ j S T U L M N, pack x y (z t) S T U → pack x y (z t) L M N →
        ¬ Disjoint ((S ∪ T ∪ U) ∩ D j) (L ∪ M ∪ N) := by
    have no : ¬ ∀ D : Fin 4 → Finset α, (Pairwise fun i j => Disjoint (D i) (D j)) →
        ∃ j S T U L M N, pack x y (z t) S T U ∧ pack x y (z t) L M N ∧
          Disjoint ((S ∪ T ∪ U) ∩ D j) (L ∪ M ∪ N) :=
      fun g => bad ⟨t,g⟩
    obtain ⟨D,u⟩ := not_forall.mp no
    exact ⟨D,(Classical.not_imp.mp u).1,fun j S T U L M N v w f =>
      (Classical.not_imp.mp u).2 ⟨j,S,T,U,L,M,N,v,w,f⟩⟩
  obtain ⟨D,d,m⟩ := ex false
  obtain ⟨E,e,n⟩ := ex true
  have h : Held x y (z false) D := ⟨px _,py _,(w false).1,(w false).2,d,m⟩
  have g : Held x y (z true) E := ⟨px _,py _,(w true).1,(w true).2,e,n⟩
  exact h.jointFalse g sep
