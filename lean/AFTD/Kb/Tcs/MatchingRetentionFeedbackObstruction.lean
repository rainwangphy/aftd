import AFTD.Prelude

/-!
# matching_retention_feedback_obstruction

Topic: combinatorics   Node: 77df2b3c0a34

Provenance: helper lemma. IN-3305, OP-4566. Counterexample to a fixed coordinate order in the proposed adaptive error game. Experiments 90622, 90626, 90628 and 90630. Masks in decreasing bit order for the queries.

On eight bits take the upward closure of masks 7,17,20,26,41,42,44,48,74,77,80,97,100,137,140,144,162,165,195,197,198,224. Exactly 56 masks lose and a mask loses exactly when its complement contains two disjoint generators. Give four candidates these allowed error masks. At each of the first five positions, most significant first, partition the candidates into two classes, possibly empty. An adversary chooses which class gets an error at that position. There is no adaptive choice of classes keeping the sum of possible allowed completions of the four prefixes at most the number of remaining answer strings at every step. Thus the fixed order defeats this proposed counting strategy.
-/

namespace Retain.Feedback

def edges : List ℕ :=
  [7,17,20,26,41,42,44,48,74,77,80,97,100,137,140,144,162,165,195,197,198,224]

def loses (x : ℕ) : Bool :=
  !(edges.any fun a => (a &&& x) == a)

def table (x : ℕ) : Bool :=
  (0x117000001130000057f000001050000137f0000017f01057f7f : ℕ).testBit x

def outsideTwo (x : ℕ) : Bool :=
  edges.any fun a => (a &&& x == 0) && edges.any fun b => b &&& (x ||| a) == 0

def leaves (d : ℕ → Bool) : ℕ → ℕ → ℕ
  | 0, x => if d x then 1 else 0
  | k+1, x => leaves d k (2*x) + leaves d k (2*x+1)

def addError (q i x : ℕ) (side : Bool) : ℕ :=
  if q.testBit i == side then 2*x+1 else 2*x

def choices : List ℕ := [3,5,6,1,2,4,7,0]

def fits (d : ℕ → Bool) (k a b c e : ℕ) : Bool :=
  decide (leaves d k a + leaves d k b + leaves d k c + leaves d k e ≤ 2^k)

def plays (d : ℕ → Bool) : ℕ → ℕ → ℕ → ℕ → ℕ → Bool
  | 0, a, b, c, e => fits d 3 a b c e
  | h+1, a, b, c, e => fits d (h+4) a b c e &&
      choices.any (fun q => [true,false].all (fun s =>
        plays d h (addError q 0 a s) (addError q 1 b s)
          (addError q 2 c s) (addError q 3 e s)))

set_option maxHeartbeats 4000000 in
lemma tab_wins : ∀ i : Fin 256, table i.val = loses i.val := by
  decide +kernel

set_option maxHeartbeats 4000000 in
lemma tab_split : ∀ i : Fin 256, table i.val = outsideTwo i.val := by
  decide +kernel

set_option maxHeartbeats 4000000 in
lemma tab_count : leaves table 8 0 = 56 := by
  decide +kernel

set_option maxHeartbeats 5000000 in
lemma play_fails : plays table 5 0 0 0 0 = false := by
  decide +kernel

end Retain.Feedback

open Retain.Feedback in
theorem matching_retention_feedback_obstruction :
    (∀ a ∈ edges, 0 < a ∧ a < 256) ∧
    (∀ i : Fin 256, table i.val = loses i.val ∧ table i.val = outsideTwo i.val) ∧
    leaves table 8 0 = 56 ∧ plays table 5 0 0 0 0 = false := by
  exact ⟨by decide +kernel, fun i => ⟨tab_wins i, tab_split i⟩, tab_count, play_fails⟩
