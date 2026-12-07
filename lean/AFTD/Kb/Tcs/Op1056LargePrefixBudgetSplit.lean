import AFTD.Prelude

/-!
# op1056_large_prefix_budget_split

Topic: combinatorics   Node: bb92b27e2025

Provenance: helper lemma. OP-1056, https://arxiv.org/html/2611.03956 §5.2; arithmetic split for the large-prefix route.

Let c,d,S,P,m,L be natural numbers with c positive, c≤d, m≤c+L, P≤2^S and 2^(2L+1)≤c. Then either 2m≤c+d+S-1 or 2P≤c.
-/

theorem op1056_large_prefix_budget_split (c d S P m L : ℕ)
    (hc : 0 < c) (hcd : c ≤ d) (hm : m ≤ c+L)
    (hp : P ≤ 2^S) (large : 2^(2*L+1) ≤ c) :
    2*m ≤ c+d+S-1 ∨ 2*P ≤ c := by
  by_cases fit : 2*m ≤ c+d+S-1
  · exact Or.inl fit
  · right
    have hs : S ≤ 2*L := by omega
    have hpow : (2:ℕ)^S ≤ 2^(2*L) := Nat.pow_le_pow_right (by decide) hs
    have h : 2*P ≤ 2*(2^(2*L)) := Nat.mul_le_mul_left 2 (hp.trans hpow)
    have eq : (2:ℕ)*(2^(2*L)) = 2^(2*L+1) := by rw [pow_succ]; omega
    omega
