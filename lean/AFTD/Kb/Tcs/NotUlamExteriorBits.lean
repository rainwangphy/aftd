import AFTD.Prelude

/-!
# not_ulam_exterior_bits

Topic: combinatorics   Node: 1a115c3ae56d

Provenance: original. Related work: OP-4544, IN-4040. Conjecture 1 of arXiv:2403.02276 for common length three, arXiv:2612.40620 Section 6. Auxiliary rank question ulam_mean_rank_spread. See state/campaigns/ulam_three_anticode/rank-projection.md. The papers do not assert the auxiliary statements.

It is false that for every natural m≥1 and every H from Boolean sequences indexed by naturals to Booleans, if UEndBits.sd m H is true then UEndBits.bound m (UEndBits.rows m H) is true. Here sd tests opposite values on complementary subsets of the first m labels, using false elsewhere. The rows are permutations of 0 through m+1 of the form A, m, B, m+1, C with H accepting the indicator of A and rejecting that of C. The bound asks for labels x,y with 3(m+3) times the row count plus twice the zero-based rank sum of x at most 2(m+3) times (m+2).descFactorial(m−1) plus twice the rank sum of y.
-/

namespace UEndBits
abbrev Row := List ℕ

def input (A : Row) (i : ℕ) := A.contains i
def sd (m : ℕ) (H : (ℕ → Bool) → Bool) : Bool :=
  (List.range m).sublists.all fun L =>
    H (input L) != H (fun i => decide (i < m) && !input L i)

def rows (m : ℕ) (H : (ℕ → Bool) → Bool) :=
  (List.range (m+2)).permutations'.filter fun w =>
    decide (w.idxOf m < w.idxOf (m+1)) &&
    H (input (w.takeWhile (· != m))) &&
    !H (input (w.reverse.takeWhile (· != m+1)))

def rank (F : List Row) (x : ℕ) :=
  (F.map fun w => w.idxOf x).sum

def bound (m : ℕ) (F : List Row) : Bool :=
  (List.range (m+2)).any fun x => (List.range (m+2)).any fun y =>
    decide (3 * (m+3) * F.length + 2 * rank F x ≤
      2 * (m+3) * (m+2).descFactorial (m-1) + 2 * rank F y)

def mixed (f : ℕ → Bool) := (f 0 && f 2) || (!f 1 && (f 0 || f 2))

end UEndBits
open UEndBits

set_option maxRecDepth 5000
set_option maxHeartbeats 1400000

theorem not_ulam_exterior_bits :
    ¬ (∀ (m : ℕ) (H : (ℕ → Bool) → Bool), 1 ≤ m → sd m H = true →
      bound m (rows m H) = true) := by
  intro h
  have ok : sd 3 mixed = true := by decide
  have bad : bound 3 (rows 3 mixed) = false := by decide
  exact Bool.false_ne_true (bad.symm.trans (h 3 mixed (by decide) ok))
