import AFTD.Prelude

/-!
# UniversallyTruthfulMechanism

Topic: mechanism_design   Node: 6adee4796af8

Provenance: formalization of a published result. Source: arXiv:2612.01633 Def. 2.1 and Lemma 2.3

A universally ex-post truthful mechanism for a single-item auction with bidder type `ι` (with decidable equality) and preordered signal spaces `S : ι → Type*` is defined as a lottery over deterministic monotone allocation rules: bundling a finite state space `State : Type*` with instance `fintypeState : Fintype State`, a probability distribution `prob : State → ℝ` satisfying `prob_nonneg` (`∀ m, 0 ≤ prob m`) and `prob_sum` (`∑ m, prob m = 1`), and a deterministic allocation function `alloc : State → ((k : ι) → S k) → Option ι` assigning at most one winning bidder at each profile in each state, satisfying monotonicity `alloc_mono`: for every state `m`, bidder `i`, profile `s`, and higher signal `si' ≥ s i`, if `alloc m s = some i` then `alloc m (Function.update s i si') = some i`.
-/

/-- A universally ex-post truthful mechanism for a single-item auction as a lottery over deterministic monotone allocation rules. -/
structure UniversallyTruthfulMechanism (ι : Type*) [DecidableEq ι] (S : ι → Type*) [∀ i, Preorder (S i)] where
  State : Type*
  fintypeState : Fintype State
  prob : State → ℝ
  prob_nonneg : ∀ m, 0 ≤ prob m
  prob_sum : ∑ m : State, prob m = 1
  alloc : State → ((k : ι) → S k) → Option ι
  alloc_mono : ∀ (m : State) (i : ι) (s : (k : ι) → S k) (si' : S i), s i ≤ si' →
    alloc m s = some i → alloc m (Function.update s i si') = some i
