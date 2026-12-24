import AFTD.Prelude
import AFTD.Kb.GameTheoryEconomics.MmsSelfDual

/-!
# mms_four_projection_obstruction

Topic: fair_division   Node: 63a401d5fa83

Provenance: helper lemma. OP-4106, session 6 of subadditive_half_mms. Compare arXiv:2612.31277 §4 and arXiv:2502.05141 Theorem 3 on the three-agent existence guarantee. Experiment 76508 and state/campaigns/subadditive_half_mms/session6.md. Computable mirror adapted from mms_ordered_projection_obstruction.

Four agents have four disjoint classes each on six goods, with a monotone self-dual rule for each class. Each two of the first three agents admit disjoint wins on exactly 15 pairs of labels, and all three can be served on exactly 43 label triples. Of the extensions of these triples by the last agent, exactly 114 fail. Projecting these failures away from any one of the first three agents gives exactly 55 distinct triples. Thus 3·114−3·55 exceeds 2(3·43−3·15), violating the proposed averaged estimate for three old rows.
-/

set_option maxHeartbeats 3000000
set_option maxRecDepth 12000
namespace MmsK4
open Finset
abbrev J := Fin 4
abbrev Q := J × J × J × J
abbrev T := J × J × J
abbrev Box := Finset (Fin 6)
abbrev Vote := Fin 6 × Fin 6 × Fin 6

-- Goods 0,1,2,3,4,5 correspond to edges 23,13,03,12,02,01 respectively.
def a : J → J → Vote :=
  ![![(5,5,5),(4,4,4),(2,2,2),(0,1,3)],
    ![(5,5,5),(3,3,3),(1,1,1),(0,2,4)],
    ![(3,3,3),(0,0,0),(4,4,4),(1,2,5)],
    ![(0,0,0),(1,1,1),(2,2,2),(3,4,5)]]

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

def duo (i j : J) (p : J × J) :=
  ∃ U ∈ moves (a i p.1), ∃ V ∈ moves (a j p.2), Disjoint U V

def trio (t : T) :=
  ∃ U ∈ moves (a 0 t.1), ∃ V ∈ moves (a 1 t.2.1), ∃ L ∈ moves (a 2 t.2.2),
    Disjoint U V ∧ Disjoint U L ∧ Disjoint V L

def quad (t : Q) :=
  ∃ U ∈ moves (a 0 t.1), ∃ V ∈ moves (a 1 t.2.1), ∃ L ∈ moves (a 2 t.2.2.1),
    ∃ M ∈ moves (a 3 t.2.2.2),
    Disjoint U V ∧ Disjoint U L ∧ Disjoint U M ∧ Disjoint V L ∧ Disjoint V M ∧ Disjoint L M

instance (i j p) : Decidable (duo i j p) := by unfold duo; infer_instance
instance (t) : Decidable (trio t) := by unfold trio; infer_instance
instance (t) : Decidable (quad t) := by unfold quad; infer_instance
def pairs (i j : J) : Finset (J × J) := univ.filter (duo i j)
def triples : Finset T := univ.filter trio
def blocked : Finset Q := univ.filter fun t => trio (t.1,t.2.1,t.2.2.1) ∧ ¬quad t

lemma duo_iff (i j : J) (p : J × J) :
    p ∈ pairs i j ↔ ∃ X Y, win (a i p.1) X ∧ win (a j p.2) Y ∧ Disjoint X Y := by
  simp only [pairs, mem_filter, mem_univ,true_and]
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

lemma quad_iff (t : Q) : quad t ↔ ∃ X Y Z D, win (a 0 t.1) X ∧ win (a 1 t.2.1) Y ∧
    win (a 2 t.2.2.1) Z ∧ win (a 3 t.2.2.2) D ∧ Disjoint X Y ∧ Disjoint X Z ∧
    Disjoint X D ∧ Disjoint Y Z ∧ Disjoint Y D ∧ Disjoint Z D := by
  constructor
  · rintro ⟨U,m,V,w,L,h,M,k,d,e,f,g,i,j⟩
    exact ⟨U,V,L,M,⟨U,m,Subset.rfl⟩,⟨V,w,Subset.rfl⟩,⟨L,h,Subset.rfl⟩,
      ⟨M,k,Subset.rfl⟩,d,e,f,g,i,j⟩
  rintro ⟨X,Y,Z,D,⟨U,m,b⟩,⟨V,w,c⟩,⟨L,h,l⟩,⟨M,k,r⟩,d,e,f,g,i,j⟩
  exact ⟨U,m,V,w,L,h,M,k,d.mono b c,e.mono b l,f.mono b r,g.mono c l,i.mono c r,j.mono l r⟩

lemma sizes : (pairs 0 1).card = 15 ∧ (pairs 0 2).card = 15 ∧ (pairs 1 2).card = 15 ∧
    triples.card = 43 ∧ blocked.card = 114 ∧
    (blocked.image fun t => (t.1,t.2.1,t.2.2.2)).card = 55 ∧
    (blocked.image fun t => (t.1,t.2.2.1,t.2.2.2)).card = 55 ∧
    (blocked.image fun t => (t.2.1,t.2.2.1,t.2.2.2)).card = 55 := by decide +kernel
end MmsK4

theorem mms_four_projection_obstruction :
    ∃ (C : Fin 4 → Fin 4 → Finset (Fin 6)) (W : Fin 4 → Fin 4 → Finset (Fin 6) → Prop)
      (P01 P02 P12 : Finset (Fin 4 × Fin 4))
      (F : Finset (Fin 4 × Fin 4 × Fin 4)) (B : Finset (Fin 4 × Fin 4 × Fin 4 × Fin 4)),
      (∀ i, Pairwise fun j l => Disjoint (C i j) (C i l)) ∧
      (∀ i j, mms_self_dual (C i j) (W i j)) ∧
      (∀ p, p ∈ P01 ↔ ∃ X Y, W 0 p.1 X ∧ W 1 p.2 Y ∧ Disjoint X Y) ∧
      (∀ p, p ∈ P02 ↔ ∃ X Y, W 0 p.1 X ∧ W 2 p.2 Y ∧ Disjoint X Y) ∧
      (∀ p, p ∈ P12 ↔ ∃ X Y, W 1 p.1 X ∧ W 2 p.2 Y ∧ Disjoint X Y) ∧
      (∀ p, p ∈ F ↔ ∃ X Y Z, W 0 p.1 X ∧ W 1 p.2.1 Y ∧ W 2 p.2.2 Z ∧
        Disjoint X Y ∧ Disjoint X Z ∧ Disjoint Y Z) ∧
      (∀ t, t ∈ B ↔ (t.1,t.2.1,t.2.2.1) ∈ F ∧ ¬ ∃ X Y Z D,
        W 0 t.1 X ∧ W 1 t.2.1 Y ∧ W 2 t.2.2.1 Z ∧ W 3 t.2.2.2 D ∧
        Disjoint X Y ∧ Disjoint X Z ∧ Disjoint X D ∧ Disjoint Y Z ∧ Disjoint Y D ∧ Disjoint Z D) ∧
      P01.card = 15 ∧ P02.card = 15 ∧ P12.card = 15 ∧ F.card = 43 ∧ B.card = 114 ∧
      (B.image fun t => (t.1,t.2.1,t.2.2.2)).card = 55 ∧
      (B.image fun t => (t.1,t.2.2.1,t.2.2.2)).card = 55 ∧
      (B.image fun t => (t.2.1,t.2.2.1,t.2.2.2)).card = 55 := by
  open MmsK4 in
    refine ⟨fun i j => support (a i j),fun i j => win (a i j),pairs 0 1,pairs 0 2,pairs 1 2,
      triples,blocked,?_,fun _ _ => vote_dual _,duo_iff 0 1,duo_iff 0 2,duo_iff 1 2,?_,?_,sizes⟩
  · intro i j l h
    fin_cases i <;> fin_cases j <;> fin_cases l <;> first | exact (h rfl).elim | decide
  · intro p
    simp [MmsK4.triples,MmsK4.trio_iff]
  intro t
  simp [MmsK4.triples,MmsK4.blocked,MmsK4.quad_iff]
