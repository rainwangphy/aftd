import AFTD.Prelude
import AFTD.Kb.GameTheoryEconomics.MmsSelfDual

/-!
# mms_ordered_projection_obstruction

Topic: fair_division   Node: 0416749d1b59

Provenance: helper lemma. OP-4106, session 5 of subadditive_half_mms. Experiments 76242, 76243 and 76245. This refutes the ordered projection estimate proposed for growth of feasible tuples. See state/campaigns/subadditive_half_mms/session5.md. Compare arXiv:2612.31277 §4 on the open question and arXiv:2502.05141 on the few-agent case.

There are three agents with three disjoint classes each on five goods and monotone self-dual winning rules. Exactly eight ordered label pairs of the first two agents admit disjoint winning sets. Exactly ten extensions of these feasible pairs by one label of the third agent fail. Projecting the failures to the first and third labels gives four pairs, while projecting to the second and third gives eight.
-/

set_option maxHeartbeats 1600000
set_option maxRecDepth 8000
namespace MmsShadow
open Finset
abbrev J := Fin 3
abbrev T := J × J × J
abbrev Box := Finset (Fin 5)
abbrev Vote := Fin 5 × Fin 5 × Fin 5

def a : J → J → Vote :=
  ![![(0,0,0),(1,2,3),(4,4,4)], ![(0,0,0),(1,1,1),(3,3,3)], ![(0,1,3),(4,4,4),(2,2,2)]]

def support (t : Vote) : Box := {t.1,t.2.1,t.2.2}
def moves (t : Vote) : Finset Box := {{t.1,t.2.1},{t.1,t.2.2},{t.2.1,t.2.2}}
def win (t : Vote) (S : Box) := ∃ U ∈ moves t, U ⊆ S

lemma vote_dual (t : Vote) : mms_self_dual (support t) (win t) := by
  constructor
  · rintro S T h ⟨U,hu,b⟩
    exact ⟨U,hu,b.trans h⟩
  intro S
  have eq (U : Box) : win t U ↔ (t.1 ∈ U ∧ t.2.1 ∈ U) ∨
      (t.1 ∈ U ∧ t.2.2 ∈ U) ∨ (t.2.1 ∈ U ∧ t.2.2 ∈ U) := by
    simp [win,moves,insert_subset_iff]
  rw [eq,eq]
  simp only [support,mem_sdiff,mem_insert,mem_singleton]
  tauto

def duo (i j : J) :=
  ∃ U ∈ moves (a 0 i), ∃ V ∈ moves (a 1 j), Disjoint U V

def trio (t : T) :=
  ∃ U ∈ moves (a 0 t.1), ∃ V ∈ moves (a 1 t.2.1), ∃ L ∈ moves (a 2 t.2.2),
    Disjoint U V ∧ Disjoint U L ∧ Disjoint V L

instance (i j) : Decidable (duo i j) := by unfold duo; infer_instance
instance (t) : Decidable (trio t) := by unfold trio; infer_instance

def pairs : Finset (J × J) := univ.filter fun p => duo p.1 p.2
def losses : Finset T := univ.filter fun t => duo t.1 t.2.1 ∧ ¬trio t

lemma duo_iff (i j : J) : duo i j ↔ ∃ X Y, win (a 0 i) X ∧ win (a 1 j) Y ∧ Disjoint X Y := by
  constructor
  · rintro ⟨U,m,V,w,d⟩
    exact ⟨U,V,⟨U,m,Subset.rfl⟩,⟨V,w,Subset.rfl⟩,d⟩
  rintro ⟨X,Y,⟨U,m,b⟩,⟨V,w,c⟩,d⟩
  exact ⟨U,m,V,w,d.mono b c⟩

lemma trio_iff (t : T) : trio t ↔ ∃ X Y Z, win (a 0 t.1) X ∧ win (a 1 t.2.1) Y ∧
    win (a 2 t.2.2) Z ∧ Disjoint X Y ∧ Disjoint X Z ∧ Disjoint Y Z := by
  constructor
  · rintro ⟨U,m,V,w,L,h,d,e,f⟩
    exact ⟨U,V,L,⟨U,m,Subset.rfl⟩,⟨V,w,Subset.rfl⟩,⟨L,h,Subset.rfl⟩,d,e,f⟩
  rintro ⟨X,Y,Z,⟨U,m,b⟩,⟨V,w,c⟩,⟨L,h,a'⟩,d,e,f⟩
  exact ⟨U,m,V,w,L,h,d.mono b c,e.mono b a',f.mono c a'⟩

lemma sizes : pairs.card = 8 ∧ losses.card = 10 ∧
    (losses.image fun t => (t.1,t.2.2)).card = 4 ∧
    (losses.image fun t => (t.2.1,t.2.2)).card = 8 := by decide

end MmsShadow

theorem mms_ordered_projection_obstruction :
    ∃ (C : Fin 3 → Fin 3 → Finset (Fin 5)) (W : Fin 3 → Fin 3 → Finset (Fin 5) → Prop)
      (F : Finset (Fin 3 × Fin 3)) (B : Finset (Fin 3 × Fin 3 × Fin 3)),
      (∀ i, Pairwise fun j l => Disjoint (C i j) (C i l)) ∧
      (∀ i j, mms_self_dual (C i j) (W i j)) ∧
      (∀ p, p ∈ F ↔ ∃ X Y, W 0 p.1 X ∧ W 1 p.2 Y ∧ Disjoint X Y) ∧
      (∀ t, t ∈ B ↔ (t.1,t.2.1) ∈ F ∧ ¬ ∃ X Y Z,
        W 0 t.1 X ∧ W 1 t.2.1 Y ∧ W 2 t.2.2 Z ∧ Disjoint X Y ∧ Disjoint X Z ∧ Disjoint Y Z) ∧
      F.card = 8 ∧ B.card = 10 ∧ (B.image fun t => (t.1,t.2.2)).card = 4 ∧
      (B.image fun t => (t.2.1,t.2.2)).card = 8 := by
  open MmsShadow in
    refine ⟨fun i j => support (a i j),fun i j => win (a i j),pairs,losses,?_,
      fun _ _ => vote_dual _,?_,?_,sizes⟩
  · intro i j l h
    fin_cases i <;> fin_cases j <;> fin_cases l <;> first | exact (h rfl).elim | decide
  · intro p
    simp [MmsShadow.pairs,MmsShadow.duo_iff]
  intro t
  simp [MmsShadow.pairs,MmsShadow.losses,MmsShadow.trio_iff]
