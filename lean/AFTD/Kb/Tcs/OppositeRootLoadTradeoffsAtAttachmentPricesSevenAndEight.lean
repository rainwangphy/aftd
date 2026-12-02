import AFTD.Prelude

/-!
# opposite_root_load_tradeoffs_at_attachment_prices_seven_and_eight

Topic: graphs   Node: 76a5980e4b56

Provenance: helper lemma. Original partial result toward OP-2092, Question 1 of arXiv:2611.26556. Related work on bounded-degree cuts: doi:10.4230/LIPIcs.IPEC.2019.19.

Three explicit simple rooted graphs have no interior 2-cut with both roots on the same side. The eight-vertex graph has attachment price eight, defined as seven times its number of edges minus fifteen times its number of interior vertices. When the roots have opposite colors and all other vertices have at most two disagreements, admissible root allowances a,b between zero and two are exactly those with a=2 or b=2. For each of two nine-vertex graphs the price is seven, and the allowable pairs are exactly those with a≥1.
-/

namespace RootProfile2092
open Finset
def row0 : Fin 8 → Finset (Fin 8)
  | 0 => {2,3}
  | 1 => {4,5,6,7}
  | 2 => {0,4,5,6,7}
  | 3 => {0,4,5,6,7}
  | 4 => {1,2,3}
  | 5 => {1,2,3}
  | 6 => {1,2,3}
  | 7 => {1,2,3}
def row1 : Fin 9 → Finset (Fin 9)
  | 0 => {4}
  | 1 => {2,3,4}
  | 2 => {1,5,6,7,8}
  | 3 => {1,5,6,7,8}
  | 4 => {0,1,5,6,7,8}
  | 5 => {2,3,4}
  | 6 => {2,3,4}
  | 7 => {2,3,4}
  | 8 => {2,3,4}
def row2 : Fin 9 → Finset (Fin 9)
  | 0 => {2}
  | 1 => {3,4,5}
  | 2 => {0,3,4,5}
  | 3 => {1,2,6,7,8}
  | 4 => {1,2,6,7,8}
  | 5 => {1,2,6,7,8}
  | 6 => {3,4,5}
  | 7 => {3,4,5}
  | 8 => {3,4,5}

def valid {n : ℕ} (row : Fin n → Finset (Fin n)) :=
  (∀ u v, u∈row v ↔ v∈row u) ∧ (∀ v, v∉row v)
def load {n : ℕ} (row : Fin n → Finset (Fin n)) (S : Finset (Fin n)) (v : Fin n) :=
  ((row v).filter (fun t => ¬(t∈S ↔ v∈S))).card
def fixed {n : ℕ} [NeZero n] (row : Fin n → Finset (Fin n)) :=
  ∀ S : Finset (Fin n), (0 : Fin n)∉S → (1 : Fin n)∉S →
    (∀ i,load row S i ≤ 2) → S=∅
def split {n : ℕ} [NeZero n] (row : Fin n → Finset (Fin n)) (a b : ℕ) : Prop :=
  ∃ S : Finset (Fin n), (0 : Fin n)∈S ∧ (1 : Fin n)∉S ∧
      ∀ i,load row S i ≤ if i=0 then a else if i=1 then b else 2
def price {n : ℕ} (row : Fin n → Finset (Fin n)) (w : ℕ) :=
  7*((∑ i, (row i).card)/2) = 15*(n-2)+w

def data0 := valid row0 ∧ price row0 8 ∧ fixed row0 ∧
  ∀ a b : Fin 3, split row0 a.val b.val ↔ (2≤a.val ∨ 2≤b.val)
def data1 := valid row1 ∧ price row1 7 ∧ fixed row1 ∧
  ∀ a b : Fin 3, split row1 a.val b.val ↔ 1≤a.val
def data2 := valid row2 ∧ price row2 7 ∧ fixed row2 ∧
  ∀ a b : Fin 3, split row2 a.val b.val ↔ 1≤a.val

end RootProfile2092

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 20000 in
open RootProfile2092 in
theorem opposite_root_load_tradeoffs_at_attachment_prices_seven_and_eight : data0 ∧ data1 ∧ data2 := by
  unfold RootProfile2092.data0 RootProfile2092.data1 RootProfile2092.data2 RootProfile2092.fixed RootProfile2092.valid RootProfile2092.price RootProfile2092.split RootProfile2092.load
  exact ⟨⟨⟨by decide,by decide⟩,by decide,by decide,by decide⟩,
    ⟨⟨by decide,by decide⟩,by decide,by decide,by decide⟩,
    ⟨⟨by decide,by decide⟩,by decide,by decide,by decide⟩⟩
