import AFTD.Prelude
import AFTD.Kb.Tcs.SchurToroidalRankOctagonFamily
import AFTD.Kb.Tcs.IsToroidal
import AFTD.Kb.Tcs.ToroidalRank

/-!
# not_schur_channel_worst_mixed_unitary_rank_upper_bound

Topic: quantum   Node: faaa0cb3a388

Provenance: helper lemma. Upper conjunct of OP-3980, proposed here. The example uses the octagon family at rank ten.

It is false that for every integer r ≥ 2 and every n ≥ r, every toroidal complex correlation matrix of order n and rank r has toroidal rank at most (r−1)²+1.
-/

open scoped BigOperators ComplexOrder in

theorem not_schur_channel_worst_mixed_unitary_rank_upper_bound :
    ¬ (∀ r : ℕ, 2 ≤ r →
    (∀ (n : ℕ) (hn : r ≤ n) (C : Matrix (Fin n) (Fin n) ℂ),
      (C.PosSemidef ∧ (∀ i, C i i = 1)) →
      (∃ (N : ℕ) (p : Fin N → ℝ) (u : Fin N → Fin n → ℂ),
        (∀ j, 0 < p j) ∧ (∑ j, p j = 1) ∧ (∀ j k, ‖u j k‖ = 1) ∧
        C = ∑ j, (p j : ℂ) • Matrix.vecMulVec (u j) (star (u j))) →
      C.rank = r →
      sInf {N : ℕ | ∃ (p : Fin N → ℝ) (u : Fin N → Fin n → ℂ),
        (∀ j, 0 < p j) ∧ (∑ j, p j = 1) ∧ (∀ j k, ‖u j k‖ = 1) ∧
        C = ∑ j, (p j : ℂ) • Matrix.vecMulVec (u j) (star (u j))} ≤ (r - 1) ^ 2 + 1)) := by
  intro hyp
  obtain ⟨C,ps,t,rank,cost⟩ := schur_toroidal_rank_octagon_family 10 18 83 (by decide) (by decide) (by decide) (by decide)
  have bound : toroidal_rank C ≤ 82 := hyp 10 (by decide) 18 (by decide) C ps t rank
  have e : toroidal_rank C = 83 := cost
  omega
