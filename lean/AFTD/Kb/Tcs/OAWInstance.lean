import AFTD.Prelude

/-!
# OAWInstance

Topic: online_algorithms   Node: 9ebc80e5ae86

Provenance: formalization of a published result. Source: arXiv:2611.35945 Section 1.1

An instance of the Online AdWords Problem with Hard Budgets (OAW-HB) with n advertisers and m queries consists of advertiser budgets B_i > 0, non-negative bids b_ij >= 0, and eligible advertiser sets E_j for each query j such that b_ij = 0 whenever i is not in E_j.
-/

/-- An instance of the Online AdWords Problem with Hard Budgets (OAW-HB) with n advertisers and m queries. -/
structure OAWInstance (n m : ℕ) where
  B : Fin n → ℝ
  B_pos : ∀ i, 0 < B i
  b : Fin n → Fin m → ℝ
  b_nonneg : ∀ i j, 0 ≤ b i j
  E : Fin m → Finset (Fin n)
  b_zero : ∀ i j, i ∉ E j → b i j = 0
