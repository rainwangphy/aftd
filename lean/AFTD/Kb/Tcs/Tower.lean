import AFTD.Prelude

/-!
# tower

Topic: online_algorithms   Node: e233be36694b

Provenance: formalization of a published result. Source: arXiv:2612.40044 Section 1.2

The tower function TWR_k(x) on natural numbers, defined by TWR_0(x) = 0, TWR_1(x) = x, and TWR_{k+1}(x) = 2^(TWR_k(x)) for k >= 1.
-/

/-- The tower function TWR_k(x) where TWR_1(x) = x and TWR_{k+1}(x) = 2^(TWR_k(x)). -/
def tower : ℕ → ℕ → ℕ
| 0, _ => 0
| 1, x => x
| k + 1, x => 2 ^ tower k x
