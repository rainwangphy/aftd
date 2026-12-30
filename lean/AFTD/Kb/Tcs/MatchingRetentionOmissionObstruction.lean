import AFTD.Prelude

/-!
# matching_retention_omission_obstruction

Topic: combinatorics   Node: 41e5d8d778ed

Provenance: helper lemma. IN-3424, OP-4566, arXiv:1801.05471 Conjecture 3. Prescribed-site tests for weighted rainbow omissions, experiments 92288, 92334 and 92397.

A cross-saturated triple of truth tables on eight bits with no singleton has omission score 212. Deleting the highest bit and greedily saturating in the three distinct orders gives scores 105, 105 and 104. Another cross-saturated triple on five bits has score 29 and every choice of a single high section on the highest bit preserves less than half.
-/

set_option maxHeartbeats 3500000
set_option maxRecDepth 6500
namespace Retain.Omissions
/-- The i-th bit of a truth table corresponds to the subset encoded by i. -/
def full (n : ℕ) : ℕ := (1 <<< (1 <<< n)) - 1
def low (n i : ℕ) : ℕ := full n / ((1 <<< (1 <<< i))+1)
def rev (n x : ℕ) : ℕ :=
  (List.range n).foldl (fun a i =>
    ((a &&& low n i) <<< (1 <<< i)) ||| ((a >>> (1 <<< i)) &&& low n i)) x
def pop (n x : ℕ) : ℕ :=
  (List.range n).foldl (fun a i =>
    (a &&& low n i) + ((a >>> (1 <<< i)) &&& low n i)) x
def cone (n e : ℕ) : ℕ :=
  (List.range n).foldl (fun a i =>
    if e.testBit i then a &&& (low n i <<< (1 <<< i)) else a) (full n)
def minimal (n a : ℕ) : ℕ :=
  (List.range n).foldl (fun m i =>
    m &&& (full n ^^^ ((a &&& low n i) <<< (1 <<< i)))) a
def expand (n a : ℕ) : ℕ :=
  (List.range (1 <<< n)).foldl (fun t e =>
    if (minimal n a).testBit e then t ||| cone n e else t) 0
/-- Pick an a-witness, then require b on the remaining sites. -/
def pair (n a b : ℕ) : ℕ :=
  (List.range (1 <<< n)).foldl (fun t e =>
    if (minimal n a).testBit e then t ||| ((b <<< e) &&& cone n e) else t) 0
def fill (n a b : ℕ) : ℕ := full n - rev n (pair n a b)
def score (n a b c : ℕ) : ℕ :=
  let x := pair n b c
  let y := pair n a c
  let z := pair n a b
  pop n x + pop n y + pop n z + pop n (x &&& y &&& z)
/-- The three colors are ordered according to the order of enlargement. -/
def greedy (n _a b c : ℕ) : ℕ :=
  let x := fill n (b &&& full n) (c &&& full n)
  let y := fill n x (c &&& full n)
  let z := fill n x y
  score n x y z
def P : ℕ := 115792082200770107218624056413768702120313390935931730529970881492143462580224
def Q : ℕ := 115792089237316195423570983127735277864264806308892224905087504829171128791264
def valid (n a b c : ℕ) : Prop :=
  expand n a = a ∧ expand n b = b ∧ expand n c = c ∧
  a = fill n b c ∧ b = fill n a c ∧ c = fill n a b
instance decValid (n a b c : ℕ) : Decidable (valid n a b c) := by unfold valid; infer_instance

def A : ℕ := 4294967038
def B : ℕ := 4278123136
def C : ℕ := 4293453984
def single (n a b c : ℕ) := score n (a >>> (1 <<< n)) (b &&& full n) (c &&& full n)
end Retain.Omissions

open Retain.Omissions in
/-- A cross-saturated triple of truth tables on eight bits with no singleton has omission score 212. Deleting the highest bit and greedily saturating in the three distinct orders gives scores 105, 105 and 104. Another cross-saturated triple on five bits has score 29 and every choice of a single high section on the highest bit preserves less than half. -/
theorem matching_retention_omission_obstruction :
    (valid 8 P P Q ∧ (∀ i : Fin 8, ¬ P.testBit (1 <<< i.val) ∧ ¬ Q.testBit (1 <<< i.val)) ∧
      score 8 P P Q = 212 ∧ greedy 7 P P Q = 105 ∧ greedy 7 P Q P = 105 ∧ greedy 7 Q P P = 104) ∧
    (valid 5 A B C ∧ score 5 A B C = 29 ∧
      2 * single 4 A B C < 29 ∧ 2 * single 4 B A C < 29 ∧ 2 * single 4 C A B < 29) := by
  refine ⟨⟨?_,?_,?_,?_,?_,?_⟩,?_,?_,?_,?_,?_⟩ <;> decide +kernel
