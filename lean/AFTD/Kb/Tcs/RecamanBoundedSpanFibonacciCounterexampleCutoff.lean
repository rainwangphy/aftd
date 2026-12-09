import AFTD.Prelude
import AFTD.Kb.Tcs.RecamanStripUnwitnessedRiseFibonacciBound
import AFTD.Kb.Tcs.FiniteWalk
import AFTD.Kb.Tcs.FiniteWalkWitnessedUpSteps
import AFTD.Kb.Tcs.FiniteWalkDownSteps
import AFTD.Kb.Tcs.RecamanWitnessLayerNegativeVariation
import AFTD.Kb.Tcs.FiniteWalkWitness

/-!
# recaman_bounded_span_fibonacci_counterexample_cutoff

Topic: combinatorics   Node: 6bed50beeff3

Provenance: helper lemma. OP-2872; arXiv:2612.03291v1 §§7.1–7.2. AFTD levelwise negative-variation bound and the finite strip question.

A counterexample to the witness–descent inequality in a height interval of width H has at most H times Fibonacci(2H+2) vertices. Thus for each given H the unrestricted-lag conjecture in that strip reduces to finitely many sign words.
-/

theorem recaman_bounded_span_fibonacci_counterexample_cutoff {N : Nat} (u : Fin (N+1) → Int)
    (hu : finite_walk N u) (b : Int) (H : Nat) (lo : ∀ i, b ≤ u i) (hi : ∀ i, u i ≤ b+H)
    (bad : (finite_walk_down_steps u).card < (finite_walk_witnessed_up_steps u).card) :
    N+1 ≤ Nat.fib (2*(H+1))*H := by
  classical
  let E := (RecamanStripCutoff.unpaid u).card
  have sub : finite_walk_witnessed_up_steps u ⊆ RecamanStripCutoff.rises u := by
    intro t ht
    exact Finset.mem_filter.mpr ⟨Finset.mem_univ _,(Finset.mem_filter.mp ht).2.1⟩
  have clr : E+(finite_walk_witnessed_up_steps u).card=(RecamanStripCutoff.rises u).card :=
    Finset.card_sdiff_add_card_eq_card sub
  have eq:=RecamanStripCutoff.net u hu
  have l:=lo 0
  have r:=hi (Fin.last N)
  have small : E+1 ≤ H := by omega
  exact (RecamanStripCutoff.fib_length u hu b H lo hi).trans (Nat.mul_le_mul_left _ small)
