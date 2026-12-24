import AFTD.Prelude
import AFTD.Kb.GameTheoryEconomics.MmsSelfDual
import AFTD.Kb.GameTheoryEconomics.MmsSelfDualLocal

/-!
# mms_adjacent_private_reserve

Topic: fair_division   Node: 828309545713

Provenance: original. Related work: OP-4106, session 6 of subadditive_half_mms. See state/campaigns/subadditive_half_mms/adjacent.md. Compare the four-agent allocation in arXiv:2502.05141 and the general question in arXiv:2612.31277 §4.

On any type with decidable equality there are two finite classes A,B with monotone self-dual predicates X,Y. A third class C t with predicate Z t can be chosen in two ways indexed by a Boolean t, with disjoint supports for these two choices and a monotone self-dual predicate for each. For each t, all three rules win on the private part of their class outside the other two. Then there exists a choice t such that for every row of four pairwise disjoint finite test sets D j there are an index j and two triples S,T,U and L,M,N of pairwise disjoint finite sets, each triple winning respectively for X,Y,Z t, for which the intersection of the two occupied unions misses D j.
-/

set_option maxHeartbeats 3000000
set_option maxRecDepth 20000

namespace MmsAnchor
open Finset
open scoped Classical
noncomputable section
variable {α : Type} [DecidableEq α]

structure Player (α : Type) [DecidableEq α] where
  C : Finset α
  W : Finset α → Prop
  dual : mms_self_dual C W

def own (x y z : Player α) := x.C \ (y.C ∪ z.C)
def fits (x y z : Player α) := x.W (own x y z) ∧ y.W (own y z x) ∧ z.W (own z x y)

def pack (x y z : Player α) (S T U : Finset α) :=
  x.W S ∧ y.W T ∧ z.W U ∧ Disjoint S T ∧ Disjoint T U ∧ Disjoint U S

structure Blocked (x y z : Player α) (D : Fin 4 → Finset α) : Prop where
  clean : fits x y z
  dis : Pairwise fun i j => Disjoint (D i) (D j)
  meet : ∀ j S T U L M N, pack x y z S T U → pack x y z L M N →
    ¬ Disjoint ((S ∪ T ∪ U) ∩ D j) (L ∪ M ∪ N)
variable {x y z u : Player α} {D E : Fin 4 → Finset α} {A B H : Finset α}

lemma clash (x : Player α) (a : x.W A) (b : x.W B) (d : Disjoint A B) : False := by
  apply (x.dual.2 _).mp a
  apply x.dual.1 _ _ _ ((mms_self_dual_local x.dual _).mpr b)
  exact fun i m => mem_sdiff.mpr ⟨(mem_inter.mp m).1,fun n => disjoint_left.mp d n (mem_inter.mp m).2⟩

lemma Blocked.spin (h : Blocked x y z D) : Blocked y z x D := by
  refine ⟨⟨h.clean.2.1,h.clean.2.2,h.clean.1⟩,h.dis,?_⟩
  rintro j S T U L M N ⟨a,b,c,f,g,l⟩ ⟨e,i,m,p,q,r⟩ d
  apply h.meet j U S T N L M ⟨c,a,b,l,f,g⟩ ⟨m,e,i,r,p,q⟩
  rwa [show U ∪ S ∪ T = S ∪ T ∪ U by ac_rfl,show N ∪ L ∪ M = L ∪ M ∪ N by ac_rfl]

lemma Blocked.turn (h : Blocked x y z D) : Blocked y x z D := by
  have f : fits y x z := by
    unfold fits own
    obtain ⟨a,b,c⟩ := h.clean
    unfold own at a b c
    rw [union_comm x.C z.C,union_comm z.C y.C,union_comm y.C x.C]
    exact ⟨b,a,c⟩
  refine ⟨f,h.dis,?_⟩
  rintro j S T U L M N ⟨a,b,c,g,i,l⟩ ⟨e,t,m,p,q,r⟩ d
  apply h.meet j T S U M L N ⟨b,a,c,g.symm,l.symm,i.symm⟩ ⟨t,e,m,p.symm,r.symm,q.symm⟩
  rwa [union_comm T S,union_comm M L]

lemma two_safe (x : Player α) (d : Pairwise fun i j => Disjoint (D i) (D j))
    (a b : Fin 4) : ∃ j, j ≠ a ∧ j ≠ b ∧ ¬ x.W (D j) := by
  have extra : ∀ a b : Fin 4, ∃ i j : Fin 4,
      i ≠ a ∧ i ≠ b ∧ j ≠ a ∧ j ≠ b ∧ i ≠ j := by decide
  obtain ⟨i,j,e,f,g,l,m⟩ := extra a b
  by_cases u : x.W (D i)
  · exact ⟨j,g,l,fun v => clash x u v (d m)⟩
  exact ⟨i,e,f,u⟩
end
end MmsAnchor

namespace MmsAnchor
open Finset
open scoped Classical
noncomputable section
variable {α : Type} [DecidableEq α]
variable {x y z u : Player α} {D E : Fin 4 → Finset α} {A B H : Finset α}
lemma cut (h : Blocked x y z D) (i : Fin 4) (w : ¬ z.W (D i)) (H : Finset α) :
    x.W (H ∪ (own x y z ∩ D i)) ∨
      y.W ((x.C \ H) ∪ (own y z x ∩ D i)) := by
  by_contra! deny
  let S := x.C \ (H ∪ (own x y z ∩ D i))
  let T := y.C \ ((x.C \ H) ∪ (own y z x ∩ D i))
  have a : x.W S := by
    have u := deny.1
    rw [x.dual.2] at u
    exact not_not.mp u
  have b : y.W T := by
    have m := deny.2
    rw [y.dual.2] at m
    exact not_not.mp m
  have c : z.W (z.C \ D i) := not_not.mp (mt (z.dual.2 _).mpr w)
  obtain ⟨r,s,t⟩ := h.clean
  apply h.meet i (own x y z) (own y z x) (z.C \ D i) S T (own z x y)
    ⟨r,s,c,?_,?_,?_⟩ ⟨a,b,t,?_,?_,?_⟩
  all_goals
    simp only [disjoint_left,S,T,own,mem_sdiff,mem_inter,mem_union]
    grind

def mark (x y z : Player α) (D : Fin 4 → Finset α) (H : Finset α) :=
  ∃ i, x.W (H ∪ (own x y z ∩ D i))

lemma jump (h : Blocked x y z D) (m : mark x y z D H)
    (away : Disjoint H (own x y z)) (q : Fin 4) :
    ∃ j, j ≠ q ∧ y.W ((H ∩ y.C) ∪ (own y z x ∩ D j)) := by
  obtain ⟨i,w⟩ := m
  obtain ⟨j,e,n,g⟩ := two_safe z h.dis q i
  refine ⟨j,e,?_⟩
  have v := cut h.turn j g H
  rw [show own y x z = own y z x by simp [own,union_comm],
      show own x z y = own x y z by simp [own,union_comm]] at v
  have r : y.W (H ∪ (own y z x ∩ D j)) := by
    refine v.resolve_right fun p => clash x w p ?_
    have d := h.dis n
    simp only [disjoint_left,own,mem_sdiff,mem_inter,mem_union] at away d ⊢
    grind
  refine y.dual.1 _ _ ?_ ((mms_self_dual_local y.dual _).mpr r)
  simp only [subset_iff,mem_inter,mem_union]
  grind

lemma step (h : Blocked x y z D) (m : mark x y z D H)
    (away : Disjoint H (own x y z)) : mark y z x D (H ∩ y.C) := by
  obtain ⟨j,_,p⟩ := jump h m away 0
  exact ⟨j,p⟩

lemma mark.grow (m : mark x y z D A) (s : A ⊆ B) : mark x y z D B := by
  obtain ⟨j,v⟩ := m
  exact ⟨j,x.dual.1 _ _ (union_subset_union s Subset.rfl) v⟩

lemma mark.turn (m : mark x y z D A) : mark x z y D A := by
  rwa [mark,show own x z y = own x y z by simp [own,union_comm]]

end
end MmsAnchor

namespace MmsAnchor
open Finset
open scoped Classical
noncomputable section
variable {α : Type} [DecidableEq α]
variable {x y z u : Player α} {D E : Fin 4 → Finset α} {A B H : Finset α}

def center (x y z : Player α) := (x.C ∩ y.C) ∩ z.C

lemma center_away (s : H ⊆ center x y z) : Disjoint H (own x y z) := by
  simp only [center,subset_iff,own,disjoint_left,mem_inter,mem_sdiff,mem_union] at s ⊢
  grind

lemma spin_center (s : H ⊆ center x y z) : H ⊆ center y z x := by
  simp only [center,subset_iff,mem_inter] at s ⊢
  grind

lemma core_jump (h : Blocked x y z D) (s : H ⊆ center x y z)
    (m : mark x y z D H) (q : Fin 4) :
    ∃ j, j ≠ q ∧ y.W (H ∪ (own y z x ∩ D j)) := by
  obtain ⟨j,e,r⟩ := jump h m (center_away s) q
  exact ⟨j,e,y.dual.1 _ _ (union_subset_union inter_subset_left Subset.rfl) r⟩

lemma core_step (h : Blocked x y z D) (s : H ⊆ center x y z)
    (m : mark x y z D H) : mark y z x D H := by
  obtain ⟨j,_,r⟩ := core_jump h s m 0
  exact ⟨j,r⟩

lemma seed (h : Blocked x y z D) (H : Finset α) :
    mark x y z D (center x y z ∩ H) ∨ mark x y z D (center x y z \ H) := by
  obtain ⟨j,_,_,a⟩ := two_safe z h.dis 0 0
  rcases cut h j a (H ∩ y.C) with r | r
  · left
    have m : mark x y z D (H ∩ y.C) := ⟨j,r⟩
    have v : mark y z x D ((H ∩ y.C) ∩ x.C) := by
      obtain ⟨l,w⟩ := m
      have p : mark x y z D (H ∩ y.C ∩ x.C) := by
        refine ⟨l,x.dual.1 _ _ ?_ ((mms_self_dual_local x.dual _).mpr w)⟩
        simp only [subset_iff,mem_inter,mem_union]
        grind
      exact (step h p (by simp only [disjoint_left,own,mem_inter,mem_sdiff,mem_union]; grind)).grow
        inter_subset_left
    have b := step h.spin v (by simp only [disjoint_left,own,mem_inter,mem_sdiff,mem_union]; grind)
    have c := step h.spin.spin b (by simp only [disjoint_left,own,mem_inter,mem_sdiff,mem_union]; grind)
    apply c.grow
    simp only [center,subset_iff,mem_inter]
    grind
  right
  have m : mark y z x D (y.C ∩ (x.C \ (H ∩ y.C))) := by
    refine ⟨j,y.dual.1 _ _ ?_ ((mms_self_dual_local y.dual _).mpr r)⟩
    simp only [subset_iff,mem_inter,mem_union]
    grind
  have v := step h.spin m
    (by simp only [disjoint_left,own,mem_inter,mem_sdiff,mem_union]; grind)
  have b := step h.spin.spin v
    (by simp only [disjoint_left,own,mem_inter,mem_sdiff,mem_union]; grind)
  apply b.grow
  simp only [center,subset_iff,mem_inter,mem_sdiff]
  grind

lemma no_two (h : Blocked x y z D) (s : A ⊆ center x y z) (t : B ⊆ center x y z)
    (m : mark x y z D A) (n : mark x y z D B) (ab : Disjoint A B) : False := by
  have v := core_step h t n
  have w := core_step h.spin (spin_center t) v
  obtain ⟨i,l⟩ := m
  obtain ⟨j,r,b⟩ := core_jump h.spin.spin (spin_center (spin_center t)) w i
  apply clash x l b
  have p := center_away s
  have q := center_away t
  have d := h.dis r
  simp only [disjoint_left,mem_inter,mem_union] at ab p q d ⊢
  grind
end
end MmsAnchor

namespace MmsAnchor
open Finset
open scoped Classical
noncomputable section
variable {α : Type} [DecidableEq α]
variable {x y z u : Player α} {D E : Fin 4 → Finset α} {A B H : Finset α}

lemma choose_index (h : Blocked x y z D) (g : Blocked x y u E) :
    ∃ j, mark x y z D (center x y z \ D j) ∧ mark x y u E (center x y u \ D j) := by
  by_contra! bad
  have yes (j) : mark x y z D (center x y z ∩ D j) ∨ mark x y u E (center x y u ∩ D j) := by
    rcases seed h (D j) with a|a
    · exact Or.inl a
    exact Or.inr ((seed g (D j)).resolve_right (bad j a))
  have clash₁ {i j} (n : i ≠ j) (a : mark x y z D (center x y z ∩ D i))
      (b : mark x y z D (center x y z ∩ D j)) : False := no_two h inter_subset_left
    inter_subset_left a b ((h.dis n).mono inter_subset_right inter_subset_right)
  have clash₂ {i j} (n : i ≠ j) (a : mark x y u E (center x y u ∩ D i))
      (b : mark x y u E (center x y u ∩ D j)) : False := no_two g inter_subset_left
    inter_subset_left a b ((h.dis n).mono inter_subset_right inter_subset_right)
  rcases yes 0 with a|a
  · exact clash₂ (i:=1) (j:=2) (by decide)
      ((yes 1).resolve_left (clash₁ (by decide) a)) ((yes 2).resolve_left (clash₁ (by decide) a))
  exact clash₁ (i:=1) (j:=2) (by decide)
    ((yes 1).resolve_right (clash₂ (by decide) a)) ((yes 2).resolve_right (clash₂ (by decide) a))

lemma conflict (h : Blocked x y z D) (g : Blocked x y u E) (sep : Disjoint z.C u.C) : False := by
  obtain ⟨j,a,b⟩ := choose_index h g
  let L := center x y z \ D j
  let R := center x y u \ D j
  have l : L ⊆ center x y z := sdiff_subset
  have r : R ⊆ center x y u := sdiff_subset
  obtain ⟨s,sj,v⟩ := core_jump h l a j
  obtain ⟨t,tj,w⟩ := core_jump h.spin (spin_center l) (core_step h l a) j
  have c := core_step g.spin (spin_center r) (core_step g r b)
  obtain ⟨p,_,m⟩ := core_jump g.spin.spin (spin_center (spin_center r)) c 0
  obtain ⟨q,qp,n⟩ := core_jump g.spin.spin (spin_center (spin_center r)) c p
  obtain ⟨_,v₀,w₀⟩ := h.clean
  have ds := h.dis sj
  have dt := h.dis tj
  have de := g.dis qp
  apply h.meet j _ _ _ _ _ _ ⟨m,v,w₀,?_,?_,?_⟩ ⟨n,v₀,w,?_,?_,?_⟩
  all_goals
    simp only [disjoint_left,L,R,center,own,mem_sdiff,mem_inter,mem_union] at sep ds dt de ⊢
    grind
end
end MmsAnchor

open MmsAnchor

theorem mms_adjacent_private_reserve {α : Type} [DecidableEq α]
    (A B : Finset α) (C : Bool → Finset α)
    (X Y : Finset α → Prop) (Z : Bool → Finset α → Prop) :
    mms_self_dual A X → mms_self_dual B Y → (∀ t, mms_self_dual (C t) (Z t)) →
    Disjoint (C false) (C true) →
    (∀ t, X (A \ (B ∪ C t)) ∧ Y (B \ (C t ∪ A)) ∧ Z t (C t \ (A ∪ B))) →
    ∃ t, ∀ D : Fin 4 → Finset α, (Pairwise fun i j => Disjoint (D i) (D j)) →
      ∃ j S T U L M N,
        (X S ∧ Y T ∧ Z t U ∧ Disjoint S T ∧ Disjoint T U ∧ Disjoint U S) ∧
        (X L ∧ Y M ∧ Z t N ∧ Disjoint L M ∧ Disjoint M N ∧ Disjoint N L) ∧
        Disjoint ((S ∪ T ∪ U) ∩ D j) (L ∪ M ∪ N) := by
  intro a b c sep win
  let x : Player α := ⟨A,X,a⟩
  let y : Player α := ⟨B,Y,b⟩
  let z (t) : Player α := ⟨C t,Z t,c t⟩
  by_contra bad
  have ex (t) : ∃ D, Blocked x y (z t) D := by
    have no : ¬ ∀ D : Fin 4 → Finset α, (Pairwise fun i j => Disjoint (D i) (D j)) →
        ∃ j S T U L M N, pack x y (z t) S T U ∧ pack x y (z t) L M N ∧
          Disjoint ((S ∪ T ∪ U) ∩ D j) (L ∪ M ∪ N) :=
      fun g => bad ⟨t,g⟩
    obtain ⟨D,u⟩ := not_forall.mp no
    exact ⟨D,win t,_root_.not_imp.mp u |>.1,fun j S T U L M N r s v =>
      (_root_.not_imp.mp u).2 ⟨j,S,T,U,L,M,N,r,s,v⟩⟩
  obtain ⟨D,h⟩ := ex false
  obtain ⟨E,g⟩ := ex true
  exact MmsAnchor.conflict h g sep
