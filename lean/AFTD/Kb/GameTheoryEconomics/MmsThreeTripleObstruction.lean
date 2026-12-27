import AFTD.Prelude

/-!
# mms_three_triple_obstruction

Topic: fair_division   Node: 7d345fed96df

Provenance: helper lemma. OP-4106, IN-2838, session 1 of subadditive_half_mms_five. Compare arXiv:2502.05141 and arXiv:2612.31277 §4. Counterexample to the proposed greedy step in experiment 81229, simplified to two grids. These are arbitrary triples, without cut hypotheses.

There exist three rows of five internally disjoint triples on the product of a two-element set and two three-element sets with no disjoint choice of one triple per row.
-/

namespace MmsTiny
open Finset
abbrev J := Fin 3
abbrev L := Fin 5
abbrev G := Fin 2 × J × J

def side (t : L) : Fin 2 := if t.val < 3 then 0 else 1
def label (t : L) : J := ⟨t.val % 3, Nat.mod_lt _ (by decide)⟩

def strip (i x : J) := univ.filter (fun p : J × J =>
  (if i = 0 then p.1 else if i = 1 then p.2 else p.1 + p.2) = x)

theorem size (i x : J) : (strip i x).card = 3 :=
  (show ∀ i x : J, (strip i x).card = 3 by decide) i x

theorem meet (i j x y : J) (ij : i ≠ j) : ∃ p, p ∈ strip i x ∧ p ∈ strip j y := by
  have h : ∀ i j x y : J, i ≠ j → ∃ p, p ∈ strip i x ∧ p ∈ strip j y := by
    decide
  exact h i j x y ij

def triple (i : J) (t : L) : Finset G :=
  (strip i (label t)).image (fun p => (side t,p))

theorem diff (i : J) : Pairwise fun a b => Disjoint (triple i a) (triple i b) := by
  intro a b ab
  refine disjoint_left.mpr ?_
  intro p ha hb
  obtain ⟨x,u,rfl⟩ := mem_image.mp ha
  obtain ⟨y,v,e⟩ := mem_image.mp hb
  obtain ⟨d,rfl⟩ := Prod.mk.inj e
  have w : label a = label b := (mem_filter.mp u).2.symm.trans (mem_filter.mp v).2
  exact ab ((show ∀ a b : L, side b = side a → label a = label b → a = b by decide) a b d w)

theorem separate {a b : L} {i j : J} (ij : i ≠ j)
    (h : Disjoint (triple i a) (triple j b)) : side a ≠ side b := by
  intro e
  obtain ⟨p,u,v⟩ := meet i j (label a) (label b) ij
  exact disjoint_left.mp h (mem_image.mpr ⟨p,u,rfl⟩) (mem_image.mpr ⟨p,v,by rw [e]⟩)
end MmsTiny

open MmsTiny Finset

theorem mms_three_triple_obstruction :
    ∃ C : Fin 3 → Fin 5 → Finset (Fin 2 × Fin 3 × Fin 3),
      (∀ i j, (C i j).card = 3) ∧
      (∀ i, Pairwise fun j k => Disjoint (C i j) (C i k)) ∧
      ¬ ∃ f : Fin 3 → Fin 5, Pairwise fun i j => Disjoint (C i (f i)) (C j (f j)) := by
  refine ⟨triple,?_,diff,?_⟩
  · intro i j
    unfold triple
    rw [card_image_of_injective _ (fun _ _ e => (Prod.mk.inj e).2),size]
  rintro ⟨f,h⟩
  have ne (i j : J) (ij : i ≠ j) : side (f i) ≠ side (f j) := separate ij (h ij)
  have a := ne 0 1 (by decide)
  have b := ne 0 2 (by decide)
  have c := ne 1 2 (by decide)
  omega
