import AFTD.Prelude
import AFTD.Kb.Tcs.BonsaiFiniteSpineWeights
import AFTD.Kb.Tcs.BonsaiForestTransformInjective
import AFTD.Kb.Tcs.BonsaiForestFamilySignature
import AFTD.Kb.Tcs.BonsaiForestFamilyEval
import AFTD.Kb.Tcs.IsBonsaiAncestorOrder
import AFTD.Kb.Tcs.BonsaiForestFamily
import AFTD.Kb.Tcs.BonsaiForestTransform
import AFTD.Kb.Tcs.G
import AFTD.Kb.Tcs.C

/-!
# bonsai_spine_recovery

Topic: combinatorics   Node: 6a7a471785a9

Provenance: helper lemma. OP-3598, arXiv:2612.18870, Conjecture 6.9 via Corollary 7.7. Extending uniform reconstruction to a bounded chain of ancestors above the central vertex. Experiments 66948 and 66956.

Equal ordered lists of side forest polynomials on the paths from two specified vertices back to their roots yield an isomorphism of the two sets of nondescendants that also matches the ancestors of the specified vertices.
-/

namespace BonsaiGraft
open Finset BonsaiCrown
open scoped Classical
noncomputable section
set_option maxHeartbeats 3800000
set_option maxRecDepth 4000
local notation "S" => Polynomial (Polynomial ℝ)
variable {n : ℕ} {A B : Fin n → Fin n → Prop} {p v q w : Fin n}
local notation "Vt" => Finset (Fin n)
variable {U V : Finset (Fin n)}
def iso (A B : Fin n → Fin n → Prop) (U V : Vt) (f : Fin n → Fin n) :=
  Set.BijOn f (↑U) (↑V) ∧ ∀ x ∈ U, ∀ y ∈ U, A x y ↔ B (f x) (f y)
def aboveIso (A B : Fin n → Fin n → Prop) (p q : Fin n) :=
  ∃ f, iso A B (outside A p) (outside B q) f ∧
    ∀ x ∈ outside A p, A x p ↔ B (f x) q

lemma link (ha : is_bonsai_ancestor_order A) (hb : is_bonsai_ancestor_order B)
    (p q : Fin n) (a : aboveIso A B p q)
    (l : U ⊆ lower A p) (r : V ⊆ lower B q) (np : p ∉ U) (nq : q ∉ V)
    (b : ∃ f, iso A B U V f) :
    ∃ f, iso A B (outside A p ∪ insert p U) (outside B q ∪ insert q V) f ∧
      f p=q ∧ ∀ x ∈ outside A p, f x ∈ outside B q := by
  obtain ⟨f,⟨hf,af⟩,path⟩ := a
  obtain ⟨g,hg,ag⟩ := b
  let k := fun x => if x ∈ outside A p then f x else if x=p then q else g x
  have left (x) (hx : x ∈ outside A p) : k x = f x := if_pos hx
  have right (x) (hx : x ∈ U) : k x = g x := by
    have nx : x ∉ outside A p := fun t => out.mp t (lo.mp (l hx))
    have ne : x≠p := by rintro rfl; exact np hx
    simp only [k,if_neg nx,if_neg ne]
  have top : k p = q := by simp [k,ha.1 p]
  have down (x) (hx : x ∈ insert p U) : A p x ∧ B q (k x) := by
    rcases mem_insert.mp hx with e|u
    · subst x; rw [top]; exact ⟨ha.1 _,hb.1 _⟩
    rw [right x u]
    exact ⟨lo.mp (l u),lo.mp (r (hg.mapsTo u))⟩
  have edge (x) (hx : x ∈ outside A p) (y) (hy : y ∈ insert p U) :
      (A x y ↔ B (k x) (k y)) ∧ (A y x ↔ B (k y) (k x)) := by
    obtain ⟨u,t⟩ := down y hy
    have s := out.mp hx
    have o := out.mp (hf.mapsTo hx)
    rw [left x hx]
    refine ⟨⟨fun j => hb.2.2.1 _ _ _ ((path x hx).mp ?_) t,fun j =>
      ha.2.2.1 _ _ _ ((path x hx).mpr ?_) u⟩,?_⟩
    · exact (ha.2.2.2.2 _ _ _ j u).resolve_right s
    · exact (hb.2.2.2.2 _ _ _ j t).resolve_right o
    exact iff_of_false (fun j => s (ha.2.2.1 _ _ _ u j)) (fun j => o (hb.2.2.1 _ _ _ t j))
  have e : ∀ x ∈ outside A p ∪ insert p U, ∀ y ∈ outside A p ∪ insert p U,
      A x y ↔ B (k x) (k y) := by
    intro x hx y hy
    rcases mem_union.mp hx with i|i <;> rcases mem_union.mp hy with j|j
    · rw [left _ i,left _ j]; exact af _ i _ j
    · exact (edge x i y j).1
    · exact (edge y j x i).2
    rcases mem_insert.mp i with a|a
    · subst x; rw [top]; exact iff_of_true (down y j).1 (down y j).2
    rcases mem_insert.mp j with b|b
    · subst y; rw [top]
      exact iff_of_false (fun z => np ((ha.2.1 x p z (down x i).1) ▸ a))
        (fun z => nq (by
          have y : k x ∈ V := by rw [right x a]; exact hg.mapsTo a
          rwa [hb.2.1 _ _ z (down x i).2] at y))
    rw [right _ a,right _ b]
    exact ag _ a _ b
  refine ⟨k,⟨⟨?_,?_,?_⟩,e⟩,top,fun x hx => by rw [left _ hx]; exact hf.mapsTo hx⟩
  · intro x hx
    rcases mem_union.mp hx with i|i
    · rw [left x i]; exact mem_union_left _ (hf.mapsTo i)
    rcases mem_insert.mp i with a|a
    · subst x; rw [top]; exact mem_union_right _ (mem_insert_self _ _)
    rw [right x a]; exact mem_union_right _ (mem_insert_of_mem (hg.mapsTo a))
  · intro x hx y hy h
    exact ha.2.1 x y ((e x hx y hy).mpr (by rw [h]; exact hb.1 _))
      ((e y hy x hx).mpr (by rw [h]; exact hb.1 _))
  intro z hz
  rcases mem_union.mp hz with i|i
  · obtain ⟨x,hx,t⟩ := hf.surjOn i
    exact ⟨x,mem_union_left _ hx,(left x hx).trans t⟩
  rcases mem_insert.mp i with a|a
  · subst z; exact ⟨p,mem_union_right _ (mem_insert_self _ _),top⟩
  obtain ⟨x,hx,t⟩ := hg.surjOn a
  exact ⟨x,mem_union_right _ (mem_insert_of_mem hx),(right x hx).trans t⟩

lemma lift (ha : is_bonsai_ancestor_order A) (hb : is_bonsai_ancestor_order B)
    (h : parent A p v) (i : parent B q w) (a : aboveIso A B p q)
    (b : ∃ f, iso A B (limb A p v) (limb B q w) f) :
    aboveIso A B v w := by
  obtain ⟨f,hf,fp,_⟩ := link ha hb p q a
    (show limb A p v ⊆ lower A p from sdiff_subset)
    (show limb B q w ⊆ lower B q from sdiff_subset) (by simp) (by simp) b
  rw [←(pieces ha h).1,←(pieces hb i).1] at hf
  refine ⟨f,hf,?_⟩
  intro x hx
  have e : A x v ↔ A x p := ⟨fun g => h.2.2 x g (by
    rintro rfl; exact out.mp hx (ha.1 _)),fun g => ha.2.2.1 _ _ _ g h.1⟩
  have y : B (f x) w ↔ B (f x) q := ⟨fun g => i.2.2 _ g (fun k =>
    out.mp (hf.1.mapsTo hx) (by rw [k]; exact hb.1 _)),fun g => hb.2.2.1 _ _ _ g i.1⟩
  rw [e,y,←fp]
  exact hf.2 x hx p (out.mpr (an ha h))

lemma recover (ha : is_bonsai_ancestor_order A) (hb : is_bonsai_ancestor_order B)
    {L M : List S} (t : Trace A v L) (s : Trace B w M) (e : L=M) : aboveIso A B v w := by
  induction t generalizing w M with
  | base v hv =>
    cases s with
    | base w hw =>
      rw [aboveIso,(root ha hv).1,(root hb hw).1]
      exact ⟨id,by simp [iso],by simp⟩
    | next => contradiction
  | @next p v L h t ih =>
    cases s with
    | base => contradiction
    | @next q w M i s =>
      obtain ⟨b,c⟩ := List.cons.inj e
      apply lift ha hb h i (ih s c)
      have size : (limb A p v).card = (limb B q w).card := by
        rw [←(bonsai_forest_family_signature ha _).1,b,(bonsai_forest_family_signature hb _).1]
      obtain ⟨f,d,j⟩ := bonsai_forest_transform_injective ha hb size (fun z _ => by
        rw [←bonsai_forest_family_eval,←bonsai_forest_family_eval,b])
      exact ⟨f,d,j⟩
end
end BonsaiGraft

theorem bonsai_spine_recovery {n : ℕ} {A B : Fin n → Fin n → Prop}
    (ha : is_bonsai_ancestor_order A) (hb : is_bonsai_ancestor_order B)
    (p q : Fin n) (L : List (Polynomial (Polynomial ℝ)))
    (a : BonsaiCrown.Trace A p L) (b : BonsaiCrown.Trace B q L) :
    ∃ f : Fin n → Fin n, Set.BijOn f (↑(BonsaiCrown.outside A p)) (↑(BonsaiCrown.outside B q)) ∧
      (∀ x ∈ BonsaiCrown.outside A p, ∀ y ∈ BonsaiCrown.outside A p, A x y ↔ B (f x) (f y)) ∧
      (∀ x ∈ BonsaiCrown.outside A p, A x p ↔ B (f x) q) := by
  obtain ⟨f,⟨d,e⟩,t⟩ := BonsaiGraft.recover ha hb a b rfl
  exact ⟨f,d,e,t⟩
