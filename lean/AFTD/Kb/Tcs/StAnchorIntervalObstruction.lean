import AFTD.Prelude

/-!
# st_anchor_interval_obstruction

Topic: graphs   Node: ee13338a3db6

Provenance: helper lemma. IN-4005, OP-3769. Conjecture 4 of arXiv:2612.21926. See state/campaigns/revised_st_conjecture.md. Experiments 103211,103226 on the owner selection rule.

For the rows, six triples and anchors in STAnchors there are no natural numbers l,r with l+2 ≤ r and r < 60 and subset B of [l,r] without consecutive integers, missing an interior position, containing every interior Isolated position, with the following rule. For each c satisfying OddInterior l r c its anchor is in [l,r] and either the anchor belongs to B or l+1 or r-1 belongs to triple c.
-/

set_option maxHeartbeats 8000000
set_option maxRecDepth 4096

namespace STAnchors

def color : Fin 18 → Fin 6 :=
  ![0,5,1,4,1,0,4,2,1,5,3,2,0,3,2,5,4,3]

def anchor (c : Fin 6) : ℕ := 54 + c.val

-- Each middle position 3j+1 belongs to its color triple. The two
-- flanking positions make a row with the anchor of the same color.
def triple : Fin 6 → List ℕ :=
  ![[1,16,37], [7,13,25], [22,34,43], [31,40,52], [10,19,49], [4,28,46]]

def rows : List (List ℕ) :=
  List.ofFn triple ++ List.ofFn (fun j : Fin 18 => [3*j.val, 3*j.val+2, anchor (color j)])

abbrev Isolated (l r i : ℕ) : Prop :=
  ∀ t ∈ rows, i ∈ t → ∀ j ∈ t, l ≤ j → j ≤ r → j = i

abbrev OddInterior (l r : ℕ) (c : Fin 6) : Prop :=
  l ∉ triple c ∧ r ∉ triple c ∧
    ((triple c).filter fun i => decide (l < i ∧ i < r)).length % 2 = 1

private abbrev Forced (l r i : ℕ) : Prop :=
  (54 ≤ i ∧ ∃ c : Fin 6, i = anchor c ∧ OddInterior l r c ∧
    l+1 ∉ triple c ∧ r-1 ∉ triple c) ∨
  (l < i ∧ i < r ∧ Isolated l r i)

-- After the interval test on anchors, only two failures need checking.
-- Every interior position is isolated, or two consecutive positions
-- are forced. This avoids enumerating sets of centers.
private lemma certificate : ∀ l r : Fin 60, l.val + 2 ≤ r.val →
    (∀ c : Fin 6, OddInterior l.val r.val c →
      l.val ≤ anchor c ∧ anchor c ≤ r.val) →
    (∀ i ∈ List.range r.val, l.val < i → Isolated l.val r.val i) ∨
    ((List.range r.val).reverse.any fun i => decide (Forced l.val r.val i ∧ Forced l.val r.val (i+1))) = true := by
  decide +kernel

end STAnchors

open STAnchors

theorem st_anchor_interval_obstruction :
    ¬ ∃ (l r : ℕ) (B : Set ℕ), l+2 ≤ r ∧ r < 60 ∧ B ⊆ Set.Icc l r ∧
      (∀ i ∈ B, i+1 ∉ B) ∧ (∃ i, l < i ∧ i < r ∧ i ∉ B) ∧
      (∀ i, l < i → i < r → Isolated l r i → i ∈ B) ∧
      (∀ c : Fin 6, OddInterior l r c →
        anchor c ∈ Set.Icc l r ∧ (anchor c ∈ B ∨ l+1 ∈ triple c ∨ r-1 ∈ triple c)) := by
  rintro ⟨l,r,B,gap,top,_,apart,⟨u,lu,ur,miss⟩,isolated,rule⟩
  have inside (c : Fin 6) (h : OddInterior l r c) : l ≤ anchor c ∧ anchor c ≤ r :=
    (rule c h).1
  have must (i : ℕ) (h : Forced l r i) : i ∈ B := by
    rcases h with ⟨_,c,rfl,odd,left,right⟩ | ⟨li,ir,iso⟩
    · exact (rule c odd).2.resolve_right (fun e => e.elim left right)
    exact isolated i li ir iso
  rcases certificate ⟨l,by omega⟩ ⟨r,top⟩ gap inside with all | bad
  · exact miss (isolated u lu ur (all u (List.mem_range.mpr ur) lu))
  simp only [List.any_eq_true,decide_eq_true_eq] at bad
  obtain ⟨i,_,hi,hj⟩ := bad
  exact apart i (must i hi) (must (i+1) hj)
