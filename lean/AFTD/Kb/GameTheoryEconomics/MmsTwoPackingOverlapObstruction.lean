import AFTD.Prelude
import AFTD.Kb.GameTheoryEconomics.MmsSelfDual

/-!
# mms_two_packing_overlap_obstruction

Topic: fair_division   Node: 63a8ce9cef5d

Provenance: helper lemma. OP-4106, session 6 of subadditive_half_mms. Simplification of experiment 76627, using the three-vote rules of mms_four_projection_obstruction.

There exist two agents each with three pairwise disjoint classes of goods from Fin 6, each class carrying a monotone self-dual winning rule. For every pair of labels there are disjoint sets winning for the corresponding rules. There is a set H of four distinct label pairs for each of which some fixed three-element set of goods is contained in the union of every such pair of disjoint winning sets. The three-element set may depend on the label pair.
-/

set_option maxHeartbeats 3000000
set_option maxRecDepth 20000
namespace MmsShared
open Finset
abbrev Box := Finset (Fin 6)
abbrev Vote := Fin 6 × Fin 6 × Fin 6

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
def x : Fin 3 → Vote := ![(0,0,0),(1,1,1),(2,3,4)]
def y : Fin 3 → Vote := ![(2,2,2),(3,3,3),(0,1,5)]
def H : Finset (Fin 3 × Fin 3) := {(0,2),(1,2),(2,0),(2,1)}
def forced (p : Fin 3 × Fin 3) : Box :=
  if p.1 = 2 then {2,3,4} else {0,1,5}
lemma sep : (Pairwise fun j k => Disjoint (support (x j)) (support (x k))) ∧
    (Pairwise fun j k => Disjoint (support (y j)) (support (y k))) := by
  unfold Pairwise
  decide +kernel
lemma active : ∀ p : Fin 3 × Fin 3, ∃ U ∈ moves (x p.1), ∃ V ∈ moves (y p.2), Disjoint U V := by
  decide +kernel
lemma pins : ∀ p ∈ H, (forced p).card = 3 ∧
    ∀ U ∈ moves (x p.1), ∀ V ∈ moves (y p.2), Disjoint U V → forced p ⊆ U ∪ V := by
  decide +kernel
end MmsShared

theorem mms_two_packing_overlap_obstruction :
    ∃ (C D : Fin 3 → Finset (Fin 6)) (W V : Fin 3 → Finset (Fin 6) → Prop)
      (H : Finset (Fin 3 × Fin 3)),
      (Pairwise fun j k => Disjoint (C j) (C k)) ∧
      (Pairwise fun j k => Disjoint (D j) (D k)) ∧
      (∀ j, mms_self_dual (C j) (W j)) ∧ (∀ j, mms_self_dual (D j) (V j)) ∧
      (∀ j k, ∃ S T, W j S ∧ V k T ∧ Disjoint S T) ∧
      H.card = 4 ∧ ∀ p ∈ H, ∃ U : Finset (Fin 6), U.card = 3 ∧
        ∀ S T, W p.1 S → V p.2 T → Disjoint S T → U ⊆ S ∪ T := by
  open MmsShared in
    refine ⟨fun j => support (x j),fun j => support (y j),fun j => win (x j),
      fun j => win (y j),H,sep.1,sep.2,fun _ => vote_dual _,fun _ => vote_dual _,?_,by decide,?_⟩
    · intro j k
      obtain ⟨u,m,v,h,d⟩ := active (j,k)
      exact ⟨u,v,⟨u,m,Finset.Subset.rfl⟩,⟨v,h,Finset.Subset.rfl⟩,d⟩
    intro p m
    obtain ⟨c,h⟩ := pins p m
    refine ⟨_,c,?_⟩
    rintro S T ⟨u,w,s⟩ ⟨v,l,t⟩ d
    exact (h u w v l (d.mono s t)).trans (Finset.union_subset_union s t)
