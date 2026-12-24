import AFTD.Prelude
import AFTD.Kb.GameTheoryEconomics.MmsUnboundedBlockedExtensions
import AFTD.Kb.GameTheoryEconomics.MmsPairReserveBound
import AFTD.Kb.GameTheoryEconomics.MmsAdjacentPrivateReserve
import AFTD.Kb.GameTheoryEconomics.MmsSelfDual

/-!
# mms_disjoint_pair_obstruction

Topic: fair_division   Node: 1af231a21c55

Provenance: helper lemma. Helper for OP-4106, IN-2706. The second alternative in mms_disjoint_pair_switch matters even for two disjoint classes. See state/campaigns/subadditive_half_mms/branches.md, experiments 76985, 76988 and 76990.

On ten goods there are three classes A,B,C with monotone self-dual predicates P,Q,R. The first two classes are disjoint, each of P,Q can win off C, and R wins on A. For each pair of predicates and every three disjoint tests, two disjoint realizations of the pair (disjoint within each realization) can have occupied unions whose intersection misses one test. The three predicates have disjoint wins together, yet there exist four disjoint tests such that every test meets the intersection of the occupied unions of any two such triple realizations.
-/

namespace MmsCorner
open Finset MmsAnchor MmsBranch
noncomputable section

abbrev Bundle := Finset (Fin 10)
def xrule (S : Bundle) :=
  (3 ∈ S ∧ (0 ∈ S ∨ 1 ∈ S ∨ (4 ∈ S ∧ 5 ∈ S ∧ 6 ∈ S))) ∨
  (0 ∈ S ∧ 1 ∈ S ∧ (4 ∈ S ∨ 5 ∈ S ∨ 6 ∈ S))
def yrule (S : Bundle) :=
  (7 ∈ S ∧ 8 ∈ S ∧ 9 ∈ S) ∨ (2 ∈ S ∧ (7 ∈ S ∨ 8 ∈ S ∨ 9 ∈ S))
def maj (a b c : Fin 10) (S : Bundle) :=
  (a ∈ S ∧ b ∈ S) ∨ (c ∈ S ∧ (a ∈ S ∨ b ∈ S))

def X : Player (Fin 10) := ⟨{0,1,3,4,5,6}, xrule, by
  constructor
  · simp only [xrule,subset_iff]
    grind
  intro S
  simp [xrule]
  grind⟩

def Y : Player (Fin 10) := ⟨{2,7,8,9}, yrule, by
  constructor
  · simp only [yrule,subset_iff]
    grind
  intro S
  simp [yrule]
  grind⟩

def Z : Player (Fin 10) := ⟨{0,1,2},maj 0 1 2,by
  constructor
  · simp only [maj,subset_iff]
    grind
  intro S
  simp [maj]
  grind⟩

lemma safe : ¬ bad X Z := by
  rintro ⟨D,h⟩
  let u : Player (Fin 10) := ⟨{3},fun S => 3 ∈ S,by
    exact ⟨fun _ _ p w => p w,fun S => by simp⟩⟩
  obtain ⟨i,a,b⟩ := both u Z h.dis
  change 3 ∉ D i at a
  have r := avoid Z b
  change Z.W ({0,1,2} \ D i) at r
  have p : X.W {3,4,5,6} := by simp [X,xrule]
  have q : X.W {0,3} := by simp [X,xrule]
  have e : Z.W {1,2} := by simp [Z,maj]
  refine h.meet i _ _ _ _ p r ?_ q e ?_ ?_
  all_goals
    simp only [disjoint_left,mem_sdiff,mem_inter,mem_union,mem_insert,mem_singleton]
    grind

def tests : Fin 4 → Bundle := ![{3},{0,4,7},{1,5,8},{2,6,9}]

def covers (S : Bundle) :=
  3 ∈ S ∧ maj 0 4 7 S ∧ maj 1 5 8 S ∧ maj 2 6 9 S

lemma force {S T U : Bundle} (x : xrule S) (y : yrule T) (z : maj 0 1 2 U)
    (xz : Disjoint S U) (yz : Disjoint T U) : covers (S ∪ T ∪ U) := by
  have h₀ : (0 : Fin 10) ∈ S → 0 ∉ U := fun h => disjoint_left.mp xz h
  have h₁ : (1 : Fin 10) ∈ S → 1 ∉ U := fun h => disjoint_left.mp xz h
  have h₂ : (2 : Fin 10) ∈ T → 2 ∉ U := fun h => disjoint_left.mp yz h
  simp only [covers,xrule,yrule,maj,mem_union] at x y z ⊢
  grind

lemma hit {S T : Bundle} (s : covers S) (t : covers T) (i : Fin 4) :
    ¬ Disjoint (S ∩ tests i) T := by
  have g (a b c : Fin 10) (p : maj a b c S) (q : maj a b c T) :
      ¬ Disjoint (S ∩ {a,b,c}) T := by
    simp only [maj,disjoint_left,mem_inter,mem_insert,mem_singleton] at p q ⊢
    grind
  fin_cases i
  · exact fun d => disjoint_left.mp d (mem_inter.mpr ⟨s.1,by decide⟩) t.1
  · exact g _ _ _ s.2.1 t.2.1
  · exact g _ _ _ s.2.2.1 t.2.2.1
  · exact g _ _ _ s.2.2.2 t.2.2.2

end
end MmsCorner


open MmsAnchor MmsBranch MmsCorner

theorem mms_disjoint_pair_obstruction :
    ∃ (A B C : Finset (Fin 10)) (P Q R : Finset (Fin 10) → Prop),
      let ok := fun (L M : Finset (Fin 10) → Prop) =>
        ∀ D : Fin 3 → Finset (Fin 10), (Pairwise fun i j => Disjoint (D i) (D j)) →
          ∃ j S T U V, L S ∧ M T ∧ Disjoint S T ∧ L U ∧ M V ∧ Disjoint U V ∧
            Disjoint ((S ∪ T) ∩ D j) (U ∪ V)
      let good := fun S T U => P S ∧ Q T ∧ R U ∧ Disjoint S T ∧ Disjoint T U ∧ Disjoint U S
      mms_self_dual A P ∧ mms_self_dual B Q ∧ mms_self_dual C R ∧
      Disjoint A B ∧ P (A \ C) ∧ Q (B \ C) ∧ R A ∧
      ok P Q ∧ ok P R ∧ ok Q R ∧ (∃ S T U, good S T U) ∧
      ∃ D : Fin 4 → Finset (Fin 10), (Pairwise fun i j => Disjoint (D i) (D j)) ∧
        ∀ i S T U L M N, good S T U → good L M N →
          ¬ Disjoint ((S ∪ T ∪ U) ∩ D i) (L ∪ M ∪ N) := by
  have usePair (x y : Player (Fin 10)) (h : ¬ bad x y) (D : Fin 3 → MmsCorner.Bundle)
      (d : Pairwise fun i j => Disjoint (D i) (D j)) :
      ∃ j S T U V, x.W S ∧ y.W T ∧ Disjoint S T ∧ x.W U ∧ y.W V ∧ Disjoint U V ∧
        Disjoint ((S ∪ T) ∩ D j) (U ∪ V) := by
    by_contra no
    exact h ⟨D,d,fun i S T U V a b c e f g k => no ⟨i,S,T,U,V,a,b,c,e,f,g,k⟩⟩
  have p : ¬ bad MmsCorner.X MmsCorner.Y := by
    apply MmsExtend.private_pair <;> norm_num [MmsCorner.X,MmsCorner.Y,MmsCorner.xrule,MmsCorner.yrule] <;> grind
  have q : ¬ bad MmsCorner.Y MmsCorner.Z := by
    apply MmsExtend.private_pair <;> norm_num [MmsCorner.Y,MmsCorner.Z,MmsCorner.yrule,MmsCorner.maj] <;> decide
  refine ⟨MmsCorner.X.C,MmsCorner.Y.C,MmsCorner.Z.C,MmsCorner.X.W,MmsCorner.Y.W,MmsCorner.Z.W,MmsCorner.X.dual,MmsCorner.Y.dual,MmsCorner.Z.dual,?_,?_,?_,?_,
    usePair MmsCorner.X MmsCorner.Y p,usePair MmsCorner.X MmsCorner.Z MmsCorner.safe,usePair MmsCorner.Y MmsCorner.Z q,⟨{3,4,5,6},{7,8,9},{0,1},?_⟩,
    MmsCorner.tests,?_,?_⟩
  · decide
  · norm_num [MmsCorner.X,MmsCorner.Z,MmsCorner.xrule] <;> decide
  · norm_num [MmsCorner.Y,MmsCorner.Z,MmsCorner.yrule] <;> decide
  · simp [MmsCorner.X,MmsCorner.Z,MmsCorner.maj]
  · norm_num [MmsCorner.X,MmsCorner.Y,MmsCorner.Z,MmsCorner.xrule,MmsCorner.yrule,MmsCorner.maj] <;> decide
  · unfold Pairwise
    decide
  rintro i S T U L M N ⟨s,t,u,_,tu,us⟩ ⟨l,m,n,_,mn,nl⟩
  exact MmsCorner.hit (MmsCorner.force s t u us.symm tu) (MmsCorner.force l m n nl.symm mn) i
