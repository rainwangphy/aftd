import AFTD.Prelude
import AFTD.Kb.GameTheoryEconomics.MmsSelfDual
import AFTD.Kb.GameTheoryEconomics.MmsTwoPrivateCenter
import AFTD.Kb.GameTheoryEconomics.MmsAdjacentPrivateReserve
import AFTD.Kb.GameTheoryEconomics.MmsSelfDualLocal

/-!
# mms_one_private_separated_reserve

Topic: fair_division   Node: 3acb0826e8db

Provenance: helper lemma. Helper for mms_three_label_reserve, OP-4106 IN-2706. See state/campaigns/subadditive_half_mms/session7.md and branches.md. Compare the mixed targets of arXiv:2502.05141 and arXiv:2612.31277 §4.

Three classes A,B,C of finite goods have monotone self-dual rules X,Y,Z and empty triple intersection. X wins outside the other two classes. Y wins outside C and Z wins outside B. Moreover Y and Z admit disjoint wins within B and C respectively avoiding all of A. For every four pairwise disjoint tests there is one test and two allocations of the chosen triple, each allocation consisting of three pairwise disjoint winning sets in order X,Y,Z, whose occupied unions have disjoint traces on the test.
-/

namespace MmsSplit
open Finset MmsAnchor
open scoped Classical
noncomputable section
variable {α : Type} [DecidableEq α]
variable {x y z : Player α} {D : Fin 4 → Finset α}
variable {G H : Finset α} {i j k : Fin 4}

structure Stuck (x y z : Player α) (G H : Finset α) (D : Fin 4 → Finset α) : Prop where
  empty : ∀ u, u ∈ x.C → u ∈ y.C → u ∈ z.C → False
  px : x.W (own x y z)
  py : y.W (y.C \ z.C)
  pz : z.W (z.C \ y.C)
  gy : G ⊆ y.C \ x.C
  hz : H ⊆ z.C \ x.C
  wy : y.W G
  wz : z.W H
  sep : Disjoint G H
  d : Pairwise fun i j => Disjoint (D i) (D j)
  meet : ∀ j S T U L M N, pack x y z S T U → pack x y z L M N →
    ¬ Disjoint ((S ∪ T ∪ U) ∩ D j) (L ∪ M ∪ N)

lemma Stuck.flip (h : Stuck x y z G H D) : Stuck x z y H G D := by
  refine ⟨fun u a b c => h.empty u a c b,?_,h.pz,h.py,h.hz,h.gy,h.wz,h.wy,h.sep.symm,h.d,?_⟩
  · simpa only [own,union_comm] using h.px
  rintro j S T U L M N ⟨s,t,u,a,b,c⟩ ⟨l,m,n,e,f,g⟩ w
  apply h.meet j S U T L N M ⟨s,u,t,c.symm,b.symm,a.symm⟩ ⟨l,n,m,g.symm,f.symm,e.symm⟩
  rwa [show S ∪ U ∪ T = S ∪ T ∪ U by ac_rfl,show L ∪ N ∪ M = L ∪ M ∪ N by ac_rfl]

lemma off (x : Player α) {T : Finset α} (a : ¬ x.W T) : x.W (x.C \ T) :=
  not_not.mp (mt (x.dual.2 _).mpr a)

lemma near (x y : Player α) (d : Pairwise fun i j => Disjoint (D i) (D j))
    (k : Fin 4) : ∃ i, i ≠ k ∧ ¬ x.W (D i) ∧ ¬ y.W (D i) := by
  obtain ⟨i,r,_,p⟩ := two_safe x d k k
  obtain ⟨j,s,n,q⟩ := two_safe x d k i
  by_cases e : y.W (D i)
  · exact ⟨j,s,q,fun f => clash y f e (d n)⟩
  exact ⟨i,r,p,e⟩

def side (x y z : Player α) (T : Finset α) := x.W (y.C ∪ (T \ z.C))

lemma Stuck.small (h : Stuck x y z G H D)
    (u : z.W (x.C ∪ D i)) (n : i ≠ j) (b : ¬ x.W (D j)) :
    y.W ((D j ∪ D i) \ x.C) := by
  by_contra no
  have c := h.empty
  have d := h.d n
  have e := h.gy
  have f := h.hz
  have a := (mms_self_dual_local z.dual _).mpr u
  refine h.meet j _ _ _ _ _ _ ⟨h.px,off y no,a,?_,?_,?_⟩
    ⟨off x b,h.wy,h.wz,?_,h.sep,?_⟩ ?_
  all_goals
    simp only [own,subset_iff,disjoint_left,mem_inter,mem_sdiff,mem_union] at d e f ⊢
    grind

lemma Stuck.noSide (h : Stuck x y z G H D) (i : Fin 4) : ¬ side z x y (D i) := by
  intro u
  obtain ⟨j,n,p,q⟩ := near x y h.d i
  have d := h.d n
  have e := h.gy
  have f := h.hz
  have c := h.empty
  have a := (mms_self_dual_local z.dual (x.C ∪ (D i \ y.C))).mpr u
  refine h.meet j _ _ _ _ _ _ ⟨h.px,off y q,a,?_,?_,?_⟩
    ⟨off x p,h.wy,h.wz,?_,h.sep,?_⟩ ?_
  all_goals
    simp only [own,subset_iff,disjoint_left,mem_inter,mem_sdiff,mem_union] at d e f ⊢
    grind

lemma Stuck.wide (h : Stuck x y z G H D) (b : ¬ y.W (D i)) : x.W (y.C ∪ D i) := by
  by_contra bad
  have a : z.W (z.C \ (x.C ∪ (D i \ y.C))) := off z (h.noSide i)
  refine h.meet i _ _ _ _ _ _ ⟨off x bad,h.py,a,?_,?_,?_⟩
    ⟨h.px,off y b,h.pz,?_,?_,?_⟩ ?_
  all_goals
    simp only [own,disjoint_left,mem_inter,mem_sdiff,mem_union]
    grind

end
end MmsSplit


namespace MmsSplit
open Finset MmsAnchor
open scoped Classical
noncomputable section
variable {α : Type} [DecidableEq α]
variable {x y z : Player α} {D : Fin 4 → Finset α}
variable {G H : Finset α} {i j k : Fin 4}

lemma Stuck.mark (h : Stuck x y z G H D) (b : ¬ z.W (D j))
    (K : Finset α) (a : ¬ x.W ((y.C \ K) ∪ (D j \ z.C))) :
    y.W (H ∪ (D j \ z.C) ∪ (x.C ∩ K)) := by
  by_contra no
  have f := h.hz
  refine h.meet j _ _ _ _ _ _ ⟨h.px,h.py,off z b,?_,?_,?_⟩
    ⟨off x a,off y no,h.wz,?_,?_,?_⟩ ?_
  all_goals
    simp only [own,subset_iff,disjoint_left,mem_inter,mem_sdiff,mem_union] at f ⊢
    grind

lemma Stuck.cross (h : Stuck x y z G H D) (jz : ¬ z.W (D j))
    (jy : ¬ y.W (D j)) (n : j ≠ i)
    (p : ¬ side x y z (D i)) (q : ¬ side x y z (D j)) : z.W (x.C ∪ D i) := by
  obtain ⟨k,r,s,ky⟩ := two_safe y h.d i j
  have c := h.empty
  have f := h.d n
  have e := h.d r
  have g := h.d s
  have v := (mms_self_dual_local x.dual _).mpr (h.wide ky)
  have lose : ¬ x.W ((z.C \ D k) ∪ (D j \ y.C)) := by
    intro a
    apply clash x v a
    simp only [disjoint_left,mem_inter,mem_sdiff,mem_union] at g ⊢
    grind
  have w : y.W (H ∪ (D j \ z.C)) := by
    have h₀ : ¬ x.W ((y.C \ ∅) ∪ (D j \ z.C)) := by simpa [side] using q
    simpa using h.mark jz ∅ h₀
  have a := (mms_self_dual_local y.dual _).mpr w
  have b := (mms_self_dual_local z.dual _).mpr (h.flip.mark jy (D k) lose)
  by_contra no
  have o : x.W (x.C \ (y.C ∪ (D i \ z.C))) := off x p
  have u := h.gy
  have t := h.hz
  have l := h.sep
  refine h.meet i _ _ _ _ _ _ ⟨o,h.py,off z no,?_,?_,?_⟩ ⟨h.px,a,b,?_,?_,?_⟩ ?_
  all_goals
    simp only [own,subset_iff,disjoint_left,mem_inter,mem_sdiff,mem_union] at u t f e l ⊢
    grind

lemma Stuck.someSide (h : Stuck x y z G H D) : ∃ i, side x y z (D i) := by
  by_contra! no
  have allZ (i : Fin 4) : z.W (x.C ∪ D i) := by
    obtain ⟨j,n,b,c⟩ := near y z h.d i
    exact h.cross c b n (no i) (no j)
  obtain ⟨i,_,_,a⟩ := two_safe x h.d 0 0
  obtain ⟨j,n,_,b⟩ := two_safe x h.d i i
  have extra : ∀ i j : Fin 4, ∃ k l : Fin 4,
      k ≠ i ∧ k ≠ j ∧ l ≠ i ∧ l ≠ j ∧ k ≠ l := by decide
  obtain ⟨k,l,ki,kj,li,lj,kl⟩ := extra i j
  apply clash y (h.small (allZ k) ki a) (h.small (allZ l) lj b)
  exact Disjoint.mono sdiff_subset sdiff_subset (disjoint_union_left.mpr
    ⟨disjoint_union_right.mpr ⟨h.d n.symm,h.d li.symm⟩,disjoint_union_right.mpr ⟨h.d kj,h.d kl⟩⟩)

lemma Stuck.absurd (h : Stuck x y z G H D) : False := by
  have same {i j : Fin 4} (u : side x y z (D i)) (v : side x z y (D j)) : i = j := by
    by_contra m
    have e := h.d m
    have c := h.empty
    apply clash x ((mms_self_dual_local x.dual (y.C ∪ (D i \ z.C))).mpr u)
      ((mms_self_dual_local x.dual (z.C ∪ (D j \ y.C))).mpr v)
    simp only [disjoint_left,mem_inter,mem_union,mem_sdiff] at e ⊢
    grind
  obtain ⟨t,pt⟩ := h.someSide
  obtain ⟨w,pw⟩ := h.flip.someSide
  have eqw := same pt pw
  subst w
  obtain ⟨j,jt,b,c⟩ := near y z h.d t
  have extra : ∀ i j : Fin 4, ∃ k l : Fin 4,
      k ≠ i ∧ k ≠ j ∧ l ≠ i ∧ l ≠ j ∧ k ≠ l := by decide
  obtain ⟨i,k,it,ij,kt,kj,ik⟩ := extra t j
  have a := h.cross c b ij.symm (fun u => it (same u pw)) (fun u => jt (same u pw))
  have e := h.flip.cross b c kj.symm (fun u => kt (same pt u).symm) (fun u => jt (same pt u).symm)
  obtain ⟨l,li,lk,p⟩ := two_safe x h.d i k
  apply clash y (h.small a li.symm p) e
  have d := h.d ik
  have f := h.d lk
  simp only [disjoint_left,mem_union,mem_sdiff] at d f ⊢
  grind

end
end MmsSplit


open MmsSplit MmsAnchor

theorem mms_one_private_separated_reserve {α : Type} [DecidableEq α]
    (A B C : Finset α) (X Y Z : Finset α → Prop) :
    mms_self_dual A X → mms_self_dual B Y → mms_self_dual C Z →
    (A ∩ B) ∩ C = ∅ → X (A \ (B ∪ C)) →
    Y (B \ C) → Z (C \ B) →
    (∃ S T, S ⊆ B \ A ∧ T ⊆ C \ A ∧ Y S ∧ Z T ∧ Disjoint S T) →
    ∀ D : Fin 4 → Finset α, (Pairwise fun i j => Disjoint (D i) (D j)) →
      ∃ j S T U L M N,
        (X S ∧ Y T ∧ Z U ∧ Disjoint S T ∧ Disjoint T U ∧ Disjoint U S) ∧
        (X L ∧ Y M ∧ Z N ∧ Disjoint L M ∧ Disjoint M N ∧ Disjoint N L) ∧
        Disjoint ((S ∪ T ∪ U) ∩ D j) (L ∪ M ∪ N) := by
  rintro a b c abc px py pz ⟨G,H,g,h,q,r,d⟩ D e
  by_contra no
  have p : Stuck (⟨A,X,a⟩ : Player α) ⟨B,Y,b⟩ ⟨C,Z,c⟩ G H D := by
    refine ⟨?_,px,py,pz,g,h,q,r,d,e,?_⟩
    · intro u i j k
      have m : u ∈ A ∩ B ∩ C := Finset.mem_inter.mpr ⟨Finset.mem_inter.mpr ⟨i,j⟩,k⟩
      simpa [abc] using m
    exact fun j S T U L M N w v z => no ⟨j,S,T,U,L,M,N,w,v,z⟩
  exact p.absurd
