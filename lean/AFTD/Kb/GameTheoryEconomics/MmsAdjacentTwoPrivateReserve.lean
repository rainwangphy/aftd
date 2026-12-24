import AFTD.Prelude
import AFTD.Kb.GameTheoryEconomics.MmsTwoPrivateCenter
import AFTD.Kb.GameTheoryEconomics.MmsAdjacentPrivateReserve
import AFTD.Kb.GameTheoryEconomics.MmsSelfDual
import AFTD.Kb.GameTheoryEconomics.MmsSelfDualLocal

/-!
# mms_adjacent_two_private_reserve

Topic: fair_division   Node: d017f148bd4a

Provenance: original. Related work: OP-4106, IN-2706, seventh session on subadditive_half_mms. See state/campaigns/subadditive_half_mms/session7.md. The general question is in arXiv:2612.31277 §4. Compare the four-agent theorem of arXiv:2502.05141 and mms_three_label_reserve.

Let A,B and two disjoint sets C_false,C_true be finite subsets of a type with decidable equality. Give them respective monotone self-dual predicates X,Y,Z_false,Z_true. For both t, X wins on A outside B and C_t, and Y wins on B outside A and C_t. Z_false wins on C_false outside A and B. Z_true wins on C_true outside A and also on C_true outside B. Some fixed Boolean t then has the following property. Given any four pairwise disjoint finite test sets D_j, there is an index j and two triples of sets each pairwise disjoint within its triple and winning for X,Y,Z_t respectively, whose occupied unions have disjoint traces on D_j.
-/

namespace MmsCycle
open Finset MmsAnchor
open scoped Classical
noncomputable section
variable {α : Type} [DecidableEq α]
variable {x y z u : Player α} {D E : Fin 4 → Finset α} {A B H K G : Finset α} {i j k : Fin 4}

lemma Held.find (h : Held x y u E) (g : Blocked x y z D) :
    ∃ j, flag x y E (center x y u \ D j) ∧ mark x y z D (center x y z \ D j) := by
  by_contra! b
  have yes (j) : flag x y E (center x y u ∩ D j) ∨ mark x y z D (center x y z ∩ D j) := by
    rcases h.split (D j) with a|a
    · exact Or.inl a
    exact Or.inr ((seed g (D j)).resolve_right (b j a))
  have c {i j} (n : i ≠ j) (a : flag x y E (center x y u ∩ D i))
      (b : flag x y E (center x y u ∩ D j)) : False := h.coherent inter_subset_left
    inter_subset_left a b ((g.dis n).mono inter_subset_right inter_subset_right)
  have r {i j} (n : i ≠ j) (a : mark x y z D (center x y z ∩ D i))
      (b : mark x y z D (center x y z ∩ D j)) : False := no_two g inter_subset_left
    inter_subset_left a b ((g.dis n).mono inter_subset_right inter_subset_right)
  rcases yes 0 with a|a
  · exact r (i:=1) (j:=2) (by decide)
      ((yes 1).resolve_left (c (by decide) a)) ((yes 2).resolve_left (c (by decide) a))
  exact c (i:=1) (j:=2) (by decide)
    ((yes 1).resolve_right (r (by decide) a)) ((yes 2).resolve_right (r (by decide) a))

lemma locking (g : Blocked x y z D) (s : H ⊆ center x y z) (c : mark x y z D H)
    (d : Disjoint H (D i)) (a : x.W A) (b : x.W B) (e : A ⊆ x.C) (f : B ⊆ x.C)
    (l : Disjoint A H) (m : Disjoint B H) : ¬ Disjoint (A ∩ D i) B := by
  intro ab
  obtain ⟨t,ti,v⟩ := core_jump g s c i
  obtain ⟨r,ri,w⟩ := core_jump g.spin (spin_center s) (core_step g s c) i
  have dt := g.dis ti
  have dr := g.dis ri
  obtain ⟨_,v₀,w₀⟩ := g.clean
  apply g.meet i _ _ _ _ _ _ ⟨a,v,w₀,?_,?_,?_⟩ ⟨b,v₀,w,?_,?_,?_⟩
  all_goals
    simp only [disjoint_left,subset_iff,center,own,mem_sdiff,mem_inter,mem_union]
      at dt dr l m e f s d ab ⊢
    grind

lemma Held.conflict (h : Held x y u E) (g : Blocked x y z D) (sep : Disjoint z.C u.C) :
    False := by
  obtain ⟨i,a,b⟩ := h.find g
  have s : center x y u \ D i ⊆ center x y u := sdiff_subset
  have t : center x y u \ D i ⊆ center y x u := by
    simpa only [center,inter_comm x.C y.C] using s
  have w := h.push s a
  obtain ⟨p,_,_,u₁⟩ := two_safe y h.dis 0 0
  obtain ⟨q,n,_,u₂⟩ := two_safe y h.dis p p
  have e := h.dis n
  have v₁ := (mms_self_dual_local x.dual _).mpr (h.flip.pass t w p u₁)
  have v₂ := (mms_self_dual_local x.dual _).mpr (h.flip.pass t w q u₂)
  refine locking (i:=i) g sdiff_subset b ?_ v₂ v₁ inter_subset_left inter_subset_left ?_ ?_ ?_
  all_goals
    simp only [disjoint_left,center,mem_sdiff,mem_inter,mem_union] at e sep ⊢
    grind

end
end MmsCycle

open MmsAnchor MmsCycle

theorem mms_adjacent_two_private_reserve {α : Type} [DecidableEq α]
    (A B : Finset α) (C : Bool → Finset α)
    (X Y : Finset α → Prop) (Z : Bool → Finset α → Prop) :
    mms_self_dual A X → mms_self_dual B Y → (∀ t, mms_self_dual (C t) (Z t)) →
    Disjoint (C false) (C true) →
    (∀ t, X (A \ (B ∪ C t)) ∧ Y (B \ (C t ∪ A))) →
    Z false (C false \ (A ∪ B)) →
    Z true (C true \ A) → Z true (C true \ B) →
    ∃ t, ∀ D : Fin 4 → Finset α, (Pairwise fun i j => Disjoint (D i) (D j)) →
      ∃ j S T U L M N,
        (X S ∧ Y T ∧ Z t U ∧ Disjoint S T ∧ Disjoint T U ∧ Disjoint U S) ∧
        (X L ∧ Y M ∧ Z t N ∧ Disjoint L M ∧ Disjoint M N ∧ Disjoint N L) ∧
        Disjoint ((S ∪ T ∪ U) ∩ D j) (L ∪ M ∪ N) := by
  intro a b c sep win p q r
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
    exact ⟨D,(_root_.not_imp.mp u).1,fun j S T U L M N v w f =>
      (_root_.not_imp.mp u).2 ⟨j,S,T,U,L,M,N,v,w,f⟩⟩
  obtain ⟨D,d,m⟩ := ex false
  obtain ⟨E,e,n⟩ := ex true
  have h : Blocked x y (z false) D := ⟨⟨(win false).1,(win false).2,p⟩,d,m⟩
  have g : Held x y (z true) E := ⟨(win true).1,(win true).2,q,r,e,n⟩
  exact g.conflict h sep
