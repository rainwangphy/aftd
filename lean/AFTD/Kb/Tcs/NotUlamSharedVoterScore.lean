import AFTD.Prelude

/-!
# not_ulam_shared_voter_score

Topic: combinatorics   Node: ee1b9901897d

Provenance: original. Related work: OP-4544, IN-4026. Testing the comparison with disjoint games for t=3 of Conjecture 1 of arXiv:2403.02276 and Section 6 of arXiv:2612.40620. This is a proposed coefficient inequality, independent of those papers. See state/campaigns/ulam_three_anticode/shared-voter.md.

It is false that for all natural numbers m,n,r with m and n at least two and r at least one, the integer UGateSplit.score m n r is nonnegative. This is the weighted coefficient sum defined in UGateSplit, using two outer factors and the normalized middle polynomial.
-/

namespace UGateSplit

def binom (a b : ℕ) : ℕ := a.factorial / (b.factorial * (a-b).factorial)

-- Coefficient of X^(i+2) in X²(1-X)^(m-1)+X^m(1-X), weighted by (i+2)!.
def outer (m i : ℕ) : ℤ :=
  ((-1 : ℤ)^i * Int.ofNat (binom (m-1) i) +
      (if i+2 = m then 1 else 0) - (if i+1 = m then 1 else 0)) *
      Int.ofNat (i+2).factorial

-- Coefficient of X^(k+r) in the integral from 0 to X of t^(r-1)(1-t)^(r-1),
-- weighted by (k+r)!.
def inner (r k : ℕ) : ℤ :=
  (-1 : ℤ)^k * Int.ofNat (binom (r-1) k) * Int.ofNat (k+r-1).factorial

def bracket (d r s : ℕ) : ℤ :=
  ((List.range r).map fun k =>
    inner r k * Int.ofNat (d.factorial / (s+k+r).factorial)).sum

def score (m n r : ℕ) : ℤ :=
  ((List.range m).map fun i => outer m i *
    ((List.range n).map fun j => outer n j *
      bracket (m+n+2*r+1) r (i+j+4)).sum).sum

end UGateSplit

set_option maxHeartbeats 1700000
set_option maxRecDepth 4000

theorem not_ulam_shared_voter_score :
    ¬ (∀ m n r : ℕ, 2 ≤ m → 2 ≤ n → 1 ≤ r → 0 ≤ UGateSplit.score m n r) := by
  intro h
  exact (by decide +kernel : ¬ 0 ≤ UGateSplit.score 11 11 7) (h 11 11 7 (by decide) (by decide) (by decide))
