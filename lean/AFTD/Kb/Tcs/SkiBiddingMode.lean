import AFTD.Prelude

/-!
# ski_bidding_mode

Topic: online_algorithms   Node: 64b0476fe486

Provenance: formalization of a published result. Source: arXiv:2612.13287, Definitions 6.1 and 6.4, Theorem 6.7 and Section 7. The two linear maps are written as complex eigenvector equations, including the table conditions. True selects the ski map C and false the bidding map B.

For ski a Boolean, n a natural, p,q maps from naturals to naturals, z complex and d,h,A complex sequences on the naturals, this predicate gives the predecessor table conditions and a complex eigenpair. Require n≥1, p(0)=0, p(n)=n, p(j)<j when 0<j<n and p nondecreasing on 0,…,n. For 0≤i<n, q(i) is between 1 and n, p(q(i))>i, and p(j)≤i for all 1≤j<q(i). Require A(0)=0. For 1≤j<n, A(j)=A(p(j))+h(j) if ski is true and A(j)=A(p(j))+d(j) otherwise. For 0≤i<n, z d(i+1)=A(i)+d(q(i)). When ski is true also require z h(j)=A(p(j))+d(j) for 1≤j<n. Require some d(j) nonzero for 1≤j≤n or, when ski is true, some h(j) nonzero for 1≤j<n. No constraints on other entries. This uses one-based d(j)=D_{j−1} and q(i)=T(i)+1.
-/

def ski_bidding_mode (ski : Bool) (n : ℕ) (p q : ℕ → ℕ)
    (z : ℂ) (d h A : ℕ → ℂ) : Prop :=
  1 ≤ n ∧ p 0 = 0 ∧ p n = n ∧
  (∀ j, 0 < j → j < n → p j < j) ∧
  (∀ i j, i ≤ j → j ≤ n → p i ≤ p j) ∧
  (∀ i, i < n → 1 ≤ q i ∧ q i ≤ n ∧ i < p (q i) ∧
    ∀ j, 1 ≤ j → j < q i → p j ≤ i) ∧
  A 0 = 0 ∧
  (∀ j, 1 ≤ j → j < n → A j = A (p j) + (if ski then h j else d j)) ∧
  (∀ i, i < n → z * d (i+1) = A i + d (q i)) ∧
  (ski = true → ∀ j, 1 ≤ j → j < n → z * h j = A (p j) + d j) ∧
  ((∃ j, 1 ≤ j ∧ j ≤ n ∧ d j ≠ 0) ∨
    (ski = true ∧ ∃ j, 1 ≤ j ∧ j < n ∧ h j ≠ 0))
