import AFTD.Prelude
import AFTD.Kb.Tcs.SkiBiddingDisjointBandBudget
import AFTD.Kb.Tcs.SkiBiddingScaledRowLower

/-!
# ski_bidding_hard_level_list

Topic: online_algorithms   Node: 242de1ba7abc

Provenance: original. Related work: AFTD OP-3623, SharpSki.Rows. Adapted from Meng, arXiv:2612.13287, Proposition 6.3 and §7. Use weak inequalities to exclude strictly better ratios and keep the original levels.

For a Boolean ski, a real t, a natural n and a real sequence D on the naturals, require t>0, SharpSki.radius ski t>0, n≥1, D(0)>0 and D(i)<D(j) for i<j<n. Require some a of type SharpSki.Rows with a.n<n, a.r=SharpSki.radius ski t, a.α=SharpSki.α ski t, a.β=SharpSki.β ski t and a.D(i)=D(i) at every i≤a.n. Thus the certificate may use just the first a.n+1 levels. Entries of D beyond the first n are arbitrary.
-/

def ski_bidding_hard_level_list (ski : Bool) (t : ℝ) (n : ℕ) (D : ℕ → ℝ) : Prop :=
  0 < t ∧ 0 < SharpSki.radius ski t ∧ 1 ≤ n ∧ 0 < D 0 ∧
  (∀ i j, i < j → j < n → D i < D j) ∧
  ∃ a : SharpSki.Rows, a.n < n ∧ a.r = SharpSki.radius ski t ∧
    a.α = SharpSki.α ski t ∧ a.β = SharpSki.β ski t ∧
    ∀ i, i ≤ a.n → a.D i = D i
