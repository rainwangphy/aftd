import AFTD.Prelude

/-!
# not_epmms_safe_accepted_pair_deletion

Topic: fair_division   Node: 6c2e329248c6

Provenance: original. Related work: OP-3130, experiments 71351–71355. Counterexample to a proposed strengthening of the rejected-pair reduction from arXiv:2612.28336 Section 4.2.

The universal safe accepted-pair deletion principle is false. Formally negate the universal assertion over lists v of natural numbers with the three explicit hypotheses (1) every entry a of v satisfies 0 < a, (2) optionsOfSize v 1 is the empty list, and (3) optionsOfSize v 2 is not the empty list. The asserted conclusion inside the negation is that (optionsOfSize v 2).any preservesTwo equals true. The goods are list positions and their values are the corresponding strictly positive entries, with repeated values allowed. An option is a sublist and its complement for which that sublist is acceptable for three agents. Preserving means every two-agent acceptable sublist of the complement is still acceptable for three after restoring the removed pair.
-/

set_option maxHeartbeats 2000000
namespace E3130
def divides : List ℕ → List (List ℕ × List ℕ)
  | [] => [([],[])]
  | a :: t => (divides t).flatMap (fun p => [(a :: p.1,p.2),(p.1,a :: p.2)])

def sumsOf : List ℕ → ℕ
  | [] => 1
  | a :: t => let s := sumsOf t; s ||| (s <<< a)

def happyWith (x y : List ℕ) : Bool :=
  let k := x.sum
  let w := y.sum
  (decide (w ≤ k + 1)) ||
    (((sumsOf (x ++ y) >>> (k+1)) % (2 ^ (w - k - 1))) == 0)

def acceptsThree (x rest : List ℕ) : Bool :=
  (divides rest).any fun p => happyWith x p.1 && happyWith x p.2
def optionsOfSize (v : List ℕ) (k : ℕ) : List (List ℕ × List ℕ) :=
  (divides v).filter fun p => p.1.length == k && acceptsThree p.1 p.2
def preservesTwo (p : List ℕ × List ℕ) : Bool :=
  (divides p.2).all fun q => !(happyWith q.1 q.2) || acceptsThree q.1 (p.1 ++ q.2)
end E3130
open E3130

theorem not_epmms_safe_accepted_pair_deletion :
    ¬ (∀ v : List ℕ, (∀ a ∈ v, 0 < a) → optionsOfSize v 1 = [] →
      optionsOfSize v 2 ≠ [] → (optionsOfSize v 2).any preservesTwo = true) := by
  intro h
  let v : List ℕ := [5,5,3,3,3,3,3,1,1]
  have o : optionsOfSize v 2 = [([5,5],[3,3,3,3,3,1,1])] := by
    unfold v
    decide +kernel
  have f := h v (by simp [v]) (by unfold v; decide +kernel) (by rw [o];simp)
  rw [o] at f
  exact (by decide +kernel : [([5,5],[3,3,3,3,3,1,1])].any preservesTwo ≠ true) f
