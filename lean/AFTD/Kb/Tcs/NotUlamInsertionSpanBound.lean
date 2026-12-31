import AFTD.Prelude
import AFTD.Kb.Tcs.UlamDistanceWitness
import AFTD.Kb.Tcs.UlamLcs

/-!
# not_ulam_insertion_span_bound

Topic: combinatorics   Node: 3eaf981bba67

Provenance: helper lemma. IN-3659, OP-4544. Conjecture 1 of arXiv:2403.02276. Theorems 1.1 and 1.2 and §6 of arXiv:2612.40620 give an exponential sufficient threshold and ask to improve it. Failed projection strategy for OP-4544, experiment 96985. This refutes only an auxiliary estimate on insertion spans.

The following proposed bound is false. Given two permutations on n symbols of exact Ulam distance d≤n, insert a fresh symbol 0 into each in two ways, shifting the original label names by one. If every cross-pair of the two choices on each side has distance at most d, the sum of the two absolute changes in the position of 0 would be at most d.
-/

namespace UBound

def insertsZero {n : ℕ} (a : Word n) (b : Word (n+1)) : Prop :=
  ∀ x y : Fin n, a.symm x < a.symm y ↔ b.symm x.succ < b.symm y.succ

def spanZero {n : ℕ} (a b : Word (n+1)) : ℕ :=
  Nat.dist (a.symm 0).val (b.symm 0).val

end UBound

open UBound

theorem not_ulam_insertion_span_bound :
    ¬ ∀ (n d : ℕ) (a b : Word n) (f g r s : Word (n+1)),
      d ≤ n → ulam_lcs n a b = n-d →
      insertsZero a f → insertsZero a g → insertsZero b r → insertsZero b s →
      n+1-d ≤ ulam_lcs (n+1) f r → n+1-d ≤ ulam_lcs (n+1) f s →
      n+1-d ≤ ulam_lcs (n+1) g r → n+1-d ≤ ulam_lcs (n+1) g s →
      spanZero f g + spanZero r s ≤ d := by
  intro h
  let a : Word 3 := Equiv.refl _
  let b : Word 3 := Equiv.swap 0 2
  let f : Word 4 := Equiv.refl _
  let g : Word 4 := (Equiv.swap 0 1).trans (Equiv.swap 2 0)
  let r : Word 4 := Equiv.swap 1 3
  let s := g.trans r
  have bad : ¬ (spanZero f g + spanZero r s ≤ 2) := by
    simp only [s,f,g,r,spanZero]
    decide +kernel
  apply bad
  apply h 3 2 a b
  all_goals
    try simp only [a,b,f,g,r,s,insertsZero]
    decide +kernel
