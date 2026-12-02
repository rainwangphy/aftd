import AFTD.Prelude
import AFTD.Kb.Tcs.TwoImmuneSharpEdgeBoundAtMostOneEdgeBetweenNoncubicVertices

/-!
# three_direct_star_requires_seven_units_of_incidence_budget

Topic: graphs   Node: 84fcf742012a

Provenance: helper lemma. OP-2092, arXiv:2611.26556, Section 5, Question 1. This is a partial result in the incidence reduction.

Four- and five-center incidence systems with three direct edges forming a star can meet every strict subset bound at cost two per edge but admit only constant center colorings. Both reach equality at total cost seven for the three edges, and the five-center example has augmented minimum degree four.
-/

open Finset
open scoped Classical
noncomputable section
namespace DirectStars2092
open ImmuneOne2092 (errors penalty)
def x (v : Bool) (k r : ℕ) := if v then k-r else r
def p (u v : Bool) : ℕ := if u=v then 0 else 1
def g1 : Finset (Fin 13) := {0,1,2,3}
def g2 : Finset (Fin 13) := {4,5,6,7}
def g3 : Finset (Fin 13) := {8,9,10,11}
def g4 : Finset (Fin 13) := {12}
def row5 : Fin 5 → Finset (Fin 13)
  | 0 => g4
  | 1 => g1
  | 2 => g2
  | 3 => g3
  | 4 => g1 ∪ g2 ∪ g3 ∪ g4
def row4 : Fin 4 → Finset (Fin 13)
  | 0 => ∅
  | 1 => g1
  | 2 => g2
  | 3 => g1 ∪ g2

theorem valid4 (a b c d : Bool) (l m : ℕ) (hl : l ≤ 4) (hm : m ≤ 4)
    (h0 : p a b + p a c + p a d ≤ 2) (h1 : x b 4 l + p a b ≤ 2)
    (h2 : x c 4 m + p a c ≤ 2) (h3 : x d 4 l + x d 4 m + p a d ≤ 2) :
    a=b ∧ b=c ∧ c=d := by
  cases a <;> cases b <;> cases c <;> cases d <;> simp_all [x,p] <;> omega

theorem valid5 (a b c d e : Bool) (l m n w : ℕ) (hl : l ≤ 4) (hm : m ≤ 4) (hn : n ≤ 4) (hw : w ≤ 1)
    (h0 : x a 1 w + p a b + p a c + p a d ≤ 2)
    (h1 : x b 4 l + p a b ≤ 2) (h2 : x c 4 m + p a c ≤ 2) (h3 : x d 4 n + p a d ≤ 2)
    (h4 : x e 4 l + x e 4 m + x e 4 n + x e 1 w ≤ 2) :
    a=b ∧ b=c ∧ c=d ∧ d=e := by
  cases a <;> cases b <;> cases c <;> cases d <;> cases e <;> simp_all [x,p] <;> omega

def hits {L : Type} (B : Set L) (U : Finset L) := (U.filter (· ∈ B)).card

theorem err_count {H L : Type} [DecidableEq L] (N : H → Finset L) (R : Set H) (B : Set L) (i : H)
    (s : Finset L) (h : N i=s) : errors N R B i = x (decide (i ∈ R)) s.card (hits B s) := by
  classical
  unfold errors
  rw [h]
  by_cases ir : i ∈ R
  · simp only [ir,iff_true,decide_true,x,Bool.true_eq,if_true]
    have t := Finset.card_filter_add_card_filter_not (s := s) (p := fun l => l ∈ B)
    unfold hits
    convert (show (s.filter (fun l => l ∉ B)).card = s.card-(s.filter (· ∈ B)).card by omega) using 2
  · simp [ir,x,hits]

theorem hits_union {L : Type} [DecidableEq L] (B : Set L) (U V : Finset L) (h : Disjoint U V) :
    hits B (U ∪ V) = hits B U+hits B V := by
  classical
  unfold hits; rw [Finset.filter_union]
  exact Finset.card_union_of_disjoint (h.mono (Finset.filter_subset _ _) (Finset.filter_subset _ _))

theorem pen {H : Type} [DecidableEq H] (R : Set H) (a b i : H) :
    penalty R a b i = if i=a ∨ i=b then p (decide (a ∈ R)) (decide (b ∈ R)) else 0 := by
  classical
  by_cases ia : i=a ∨ i=b <;> by_cases ar : a∈R <;> by_cases br : b∈R <;> simp [penalty,p,ia,ar,br]

def cap {H L : Type} [DecidableEq H] [DecidableEq L] (N : H → Finset L) (a b c d : H) (R : Set H) (B : Set L) :=
    ∀ i, errors N R B i + penalty R a b i + penalty R a c i + penalty R a d i ≤ 2

theorem same4 (R : Set (Fin 4)) (B : Set (Fin 13)) (h : cap row4 0 1 2 3 R B) :
    ∀ i, i∈R ↔ (0 : Fin 4)∈R := by
  classical
  have b1 : g1.card=4 := by decide
  have b2 : g2.card=4 := by decide
  have dj : Disjoint g1 g2 := by decide
  have h0 := h 0; have h1 := h 1; have h2 := h 2; have h3 := h 3
  simp only [err_count _ _ _ _ _ rfl,pen,row4,Finset.card_empty,Finset.card_union_of_disjoint dj,
    hits_union _ _ _ dj,b1,b2] at h0 h1 h2 h3
  norm_num [Fin.isValue] at h0 h1 h2 h3
  have l : hits B g1 ≤ 4 := (Finset.card_filter_le _ _).trans b1.le
  have m : hits B g2 ≤ 4 := (Finset.card_filter_le _ _).trans b2.le
  have sep (v : Bool) : x v 8 (hits B g1+hits B g2)=x v 4 (hits B g1)+x v 4 (hits B g2) := by
    cases v <;> simp [x] <;> omega
  have empty (v : Bool) : x v 0 (hits B ∅)=0 := by cases v <;> simp [x,hits]
  rw [empty,zero_add] at h0
  rw [sep] at h3
  obtain ⟨ab,bc,cd⟩ := valid4 _ _ _ _ _ _ l m h0 h1 h2 h3
  intro i; fin_cases i <;> simp_all

theorem same5 (R : Set (Fin 5)) (B : Set (Fin 13)) (h : cap row5 0 1 2 3 R B) :
    ∀ i, i∈R ↔ (0 : Fin 5)∈R := by
  classical
  have b1 : g1.card=4 := by decide
  have b2 : g2.card=4 := by decide
  have b3 : g3.card=4 := by decide
  have b4 : g4.card=1 := by decide
  have d1 : Disjoint g1 g2 := by decide
  have d2 : Disjoint (g1 ∪ g2) g3 := by decide
  have d3 : Disjoint (g1 ∪ g2 ∪ g3) g4 := by decide
  have h0 := h 0; have h1 := h 1; have h2 := h 2; have h3 := h 3; have h4 := h 4
  simp only [err_count _ _ _ _ _ rfl,pen,row5,Finset.card_union_of_disjoint d1,
    Finset.card_union_of_disjoint d2,Finset.card_union_of_disjoint d3,hits_union _ _ _ d1,
    hits_union _ _ _ d2,hits_union _ _ _ d3,b1,b2,b3,b4] at h0 h1 h2 h3 h4
  norm_num [Fin.isValue] at h0 h1 h2 h3 h4
  have l : hits B g1 ≤ 4 := (Finset.card_filter_le _ _).trans b1.le
  have m : hits B g2 ≤ 4 := (Finset.card_filter_le _ _).trans b2.le
  have n : hits B g3 ≤ 4 := (Finset.card_filter_le _ _).trans b3.le
  have w : hits B g4 ≤ 1 := (Finset.card_filter_le _ _).trans b4.le
  have sep (v : Bool) : x v 13 (hits B g1+hits B g2+hits B g3+hits B g4) =
      x v 4 (hits B g1)+x v 4 (hits B g2)+x v 4 (hits B g3)+x v 1 (hits B g4) := by
    cases v <;> simp [x] <;> omega
  rw [sep] at h4
  obtain ⟨ab,bc,cd,de⟩ := valid5 _ _ _ _ _ _ _ _ _ l m n w h0 h1 h2 h3 h4
  intro i; fin_cases i <;> simp_all

end DirectStars2092
end

open DirectStars2092 in
theorem three_direct_star_requires_seven_units_of_incidence_budget :
    (∀ S : Finset (Fin 4), 2 ≤ S.card → (∑ i ∈ S,(row4 i).card)+
      2*((if 0 ∈ S ∧ 1 ∈ S then 1 else 0)+(if 0 ∈ S ∧ 2 ∈ S then 1 else 0)+(if 0 ∈ S ∧ 3 ∈ S then 1 else 0)) <
      (S.biUnion row4).card+5*(S.card-1)) ∧
    (∀ S : Finset (Fin 5), 2 ≤ S.card → (∑ i ∈ S,(row5 i).card)+
      2*((if 0 ∈ S ∧ 1 ∈ S then 1 else 0)+(if 0 ∈ S ∧ 2 ∈ S then 1 else 0)+(if 0 ∈ S ∧ 3 ∈ S then 1 else 0)) <
      (S.biUnion row5).card+5*(S.card-1)) ∧
    (∑ i : Fin 4,(row4 i).card)+7=(Finset.univ.biUnion row4).card+15 ∧
    (∑ i : Fin 5,(row5 i).card)+7=(Finset.univ.biUnion row5).card+20 ∧
    (∀ i : Fin 5, 4 ≤ (row5 i).card+(if i=0 then 3 else if i=4 then 0 else 1)) ∧
    (∀ R B, cap row4 0 1 2 3 R B → ∀ i, i∈R ↔ (0 : Fin 4)∈R) ∧
    (∀ R B, cap row5 0 1 2 3 R B → ∀ i, i∈R ↔ (0 : Fin 5)∈R) := by
  exact ⟨by decide,by decide,by decide,by decide,by decide,same4,same5⟩
