import AFTD.Prelude
import AFTD.Kb.GameTheoryEconomics.MmsSelfDual
import AFTD.Kb.GameTheoryEconomics.MmsSelfDualLocal

/-!
# mms_four_trace_cut

Topic: fair_division   Node: 6c3be7b91542

Provenance: helper lemma. Helper for OP-4106, mms_three_label_reserve. Adapt the mixed (4,3,1) cut from arXiv:2502.05141 Lemma 6 to occupied sets with test-dependent traces, IN-2706 experiment 76903.

Suppose F is an arbitrary predicate on finite sets of a type with decidable equality, W is a monotone self-dual predicate on a finite set Z, and there are three pairwise disjoint finite test sets D_i. There are four pairwise disjoint finite sets A_false,A_true,B_false,B_true. For every i and Booleans a,b there are two F sets S,T whose intersections with Z are contained in A_a,B_b respectively and whose traces on D_i are disjoint. Then for some i there exist F sets S,T and W sets U,V such that S is disjoint from U, T is disjoint from V, and the two occupied unions S∪U, T∪V have disjoint traces on D_i.
-/

open Finset
namespace MmsGrid
open scoped Classical
noncomputable section
variable {α : Type} [DecidableEq α]

def cost (A : Bool → Finset α) (b : Bool) (d : Finset α) :=
  A b ∪ (d \ A (!b))

lemma twice (Z : Finset α) (W : Finset α → Prop) (w : mms_self_dual Z W)
    (D : Fin 3 → Finset α) (dis : Pairwise fun i j => Disjoint (D i) (D j))
    (A : Bool → Finset α) (h : Disjoint (A false) (A true)) :
    ∃ (b : Bool) (l : Fin 3), ∀ i, i ≠ l → W (Z \ cost A b (D i)) := by
  have opp (i j : Fin 3) (n : i ≠ j)
      (a : W (cost A false (D i))) (b : W (cost A true (D j))) : False := by
    have d := dis n
    apply (w.2 _).mp a
    apply w.1 _ _ _ ((mms_self_dual_local w _).mpr b)
    simp only [cost, Bool.not_false, Bool.not_true, disjoint_left, subset_iff, mem_inter,
      mem_union, mem_sdiff] at h d ⊢
    grind
  have win (b : Bool) (i) (n : ¬ W (cost A b (D i))) :
      W (Z \ cost A b (D i)) := not_not.mp (mt (w.2 _).mpr n)
  by_cases e : ∃ i, W (cost A false (D i))
  · obtain ⟨i,a⟩ := e
    exact ⟨true,i,fun j n => win true j (opp i j n.symm a)⟩
  exact ⟨false,0,fun i _ => win false i (fun a => e ⟨i,a⟩)⟩
end
end MmsGrid

open MmsGrid

theorem mms_four_trace_cut {α : Type} [DecidableEq α]
    (Z : Finset α) (W F : Finset α → Prop)
    (D : Fin 3 → Finset α) (A B : Bool → Finset α) :
    mms_self_dual Z W → (Pairwise fun i j => Disjoint (D i) (D j)) →
    Disjoint (A false) (A true) → Disjoint (B false) (B true) →
    (∀ a b, Disjoint (A a) (B b)) →
    (∀ (i : Fin 3) (a b : Bool), ∃ S T, F S ∧ F T ∧ S ∩ Z ⊆ A a ∧ T ∩ Z ⊆ B b ∧
        Disjoint (S ∩ D i) T) →
    ∃ i S T U V, F S ∧ F T ∧ W U ∧ W V ∧ Disjoint S U ∧ Disjoint T V ∧
      Disjoint ((S ∪ U) ∩ D i) (T ∪ V) := by
  intro w d p q h supply
  obtain ⟨a,j,wa⟩ := twice Z W w D d A p
  obtain ⟨b,k,wb⟩ := twice Z W w D d B q
  have ex : ∀ j k : Fin 3, ∃ i, i ≠ j ∧ i ≠ k := by decide
  obtain ⟨i,r,t⟩ := ex j k
  obtain ⟨S,T,c,e,f,g,m⟩ := supply i a b
  refine ⟨i,S,T,_,_,c,e,wa i r,wb i t,?_,?_,?_⟩
  all_goals
    have l := h (!a) (!b)
    have x := h a (!b)
    have y := h (!a) b
    simp only [cost,subset_iff,disjoint_left,mem_inter,mem_union,mem_sdiff] at f g m l x y ⊢
    grind
