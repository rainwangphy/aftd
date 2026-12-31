import AFTD.Prelude

/-!
# RandomizedOnlineSortingPolicy

Topic: online_algorithms   Node: 629070499d14

Provenance: original. Related work: arXiv:2610.15438, Section 1.1

For natural numbers n and m, a RandomizedOnlineSortingPolicy n m packages a finite sample space Ω with Fintype Ω, a probability mass function prob : Ω → ℝ with prob ω ≥ 0 and sum 1, and a placement function placement : Ω → (Fin n → ℝ) → Fin n → Fin m such that for all ω, the placement is injective from Fin n to Fin m and causal (if two real sequences agree up to time t, the placement at time t agrees).
-/

/-- A randomized online placement policy for placing n items into m cells. -/
structure RandomizedOnlineSortingPolicy (n m : ℕ) where
  Ω : Type
  instFintype : Fintype Ω
  prob : Ω → ℝ
  prob_nonneg : ∀ ω, 0 ≤ prob ω
  prob_sum : by letI := instFintype; exact ∑ ω, prob ω = 1
  placement : Ω → (Fin n → ℝ) → Fin n → Fin m
  injective : ∀ ω y, Function.Injective (placement ω y)
  causal : ∀ ω (t : Fin n) (y y' : Fin n → ℝ), (∀ i ≤ t, y i = y' i) → placement ω y t = placement ω y' t
