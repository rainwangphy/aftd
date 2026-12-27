import AFTD.Prelude
import AFTD.Kb.GameTheoryEconomics.IsEjrCohesiveGroup
import AFTD.Kb.GameTheoryEconomics.IsEjrCommittee
import AFTD.Kb.GameTheoryEconomics.EjrRankingOfCrossingIntersections
import AFTD.Kb.GameTheoryEconomics.EjrCommonVoterOfThree

/-!
# ejr_ranking_four_sizes

Topic: social_choice   Node: ab29b8b73d5b

Provenance: original. Related work: OP-22, arXiv:2007.01795 open question 2. Compare arXiv:2302.01989 Proposition 8 for two adjacent sizes and arXiv:2612.35194 page 2 for the open prefix question. This extends the three-size argument in ejr_ranking_window.

In every approval election with a positive number of voters and m candidates, for all natural numbers a ≤ t ≤ m with t ≤ a+3 there is a single permutation of the candidates whose first k candidates satisfy extended justified representation at size k simultaneously for every k from a through t inclusive.
-/

private theorem ejr_overrun_large {n k t r L g : ℕ}
    (hn : 0 < n) (ht : 0 < t) (short : t ≤ k+3) (kt : k ≤ t)
    (rl : r < L) (co : L*n ≤ g*t)
    (bad : ¬ (r*n ≤ g*k ∨ (r*n < g*k+n ∧ r*n+n ≤ g*k+3*g))) :
    2*t ≤ 3*(r+1) := by
  clear ht kt
  have lower : (r+1)*n ≤ g*t := (Nat.mul_le_mul_right n (show r+1 ≤ L from rl)).trans co
  have upper := lower.trans (Nat.mul_le_mul_left g short)
  rw [Nat.add_mul, Nat.one_mul, Nat.mul_add, Nat.mul_comm g 3] at upper
  have abovePrice : g*k+n ≤ r*n := by omega
  have h₁ := Nat.mul_le_mul_right k lower
  have h₂ := Nat.mul_le_mul_right t abovePrice
  have h₃ := Nat.mul_le_mul_left ((r+1)*n) short
  have h : n*(2*t) ≤ n*(3*(r+1)) := by linarith only [h₁,h₂,h₃]
  exact Nat.le_of_mul_le_mul_left h hn

theorem ejr_ranking_four_sizes {n m a t : ℕ}
    (A : Fin n → Finset (Fin m)) (hn : 0 < n) (atop : a ≤ t) (top : t ≤ m)
    (short : t ≤ a+3) :
    ∃ σ : Equiv.Perm (Fin m), ∀ k : ℕ, a ≤ k → k ≤ t →
      is_ejr_committee A k (Finset.univ.filter fun c => (σ c).val < k) := by
  apply ejr_ranking_of_crossing_intersections A hn atop top
  intro L G gc k ak kt r hr rl H hc gh bad q rq ql F fc tie meet
  have ht : 0 < t := by
    by_contra! h
    have size := gc.1
    have pos := Nat.mul_pos (hr.trans rl.le) hn
    rw [show t = 0 by omega,mul_zero] at size
    omega
  have big := ejr_overrun_large hn ht (by omega : t ≤ k+3) kt rl gc.1 bad
  have two {j b : ℕ} (rj : r < j) (co : j*n ≤ b*t) : 2*n ≤ 3*b := by
    apply Nat.le_of_mul_le_mul_right _ ht
    calc
      2*n*t = (2*t)*n := by ring
      _ ≤ 3*(r+1)*n := Nat.mul_le_mul_right n big
      _ ≤ 3*j*n := Nat.mul_le_mul_right n (Nat.mul_le_mul_left 3 rj)
      _ = 3*(j*n) := Nat.mul_assoc _ _ _
      _ ≤ 3*(b*t) := Nat.mul_le_mul_left 3 co
      _ = _ := (Nat.mul_assoc _ _ _).symm
  have g := two rl gc.1
  exact ejr_common_voter_of_three F G H (two rq fc.1) g (by omega)
