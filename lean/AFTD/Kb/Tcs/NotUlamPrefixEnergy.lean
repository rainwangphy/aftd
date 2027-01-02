import AFTD.Prelude

/-!
# not_ulam_prefix_energy

Topic: combinatorics   Node: 59cb3da7e6e5

Provenance: original. Related work: OP-4544, IN-4040. Auxiliary obstructions for common length three in arXiv:2403.02276 Conjecture 1 and arXiv:2612.40620 Section 6. See state/campaigns/ulam_three_anticode/rank-routes.md and first-witness.md. The papers do not assert the auxiliary conjectures.

It is false that for every natural n≥2 and every Boolean function H on lists of natural numbers with UOddPrefix.odd n H = true we have 3 times UOddPrefix.energy n H at most (n+1) times (n!) cubed. Odd means opposite decisions on reversed permutations. Energy sums over all prefix lengths from zero through n and all permutations of n letters the square of n! times the difference of acceptance probabilities conditioned on the prefix and on its reversal.
-/

namespace UOddPrefix
abbrev Row := List ℕ
def rows (n : ℕ) : List Row := (List.range n).permutations'
def odd (n : ℕ) (H : Row → Bool) : Bool :=
  (rows n).all fun w => H w != H w.reverse

def num (n k : ℕ) (H : Row → Bool) (u : Row) :=
  ((rows n).filter fun w => H w && (w.take k == u)).length

def piece (n k : ℕ) (H : Row → Bool) (w : Row) :=
  let u := w.take k
  (n.descFactorial k * Nat.dist (num n k H u) (num n k H u.reverse))^2

def energy (n : ℕ) (H : Row → Bool) :=
  ((List.range (n+1)).map fun k => ((rows n).map (piece n k H)).sum).sum

def alt (w : Row) : Bool := w == [0,2,1] || w == [1,0,2] || w == [2,1,0]
end UOddPrefix
open UOddPrefix

theorem not_ulam_prefix_energy :
    ¬ (∀ (n : ℕ) (H : UOddPrefix.Row → Bool), 2 ≤ n → odd n H = true →
      3 * energy n H ≤ (n+1) * n.factorial^3) := by
  intro h
  have a : odd 3 alt = true := by decide
  have b : energy 3 alt = 432 := by decide
  have c := h 3 alt (by decide) a
  rw [b] at c
  revert c
  decide
