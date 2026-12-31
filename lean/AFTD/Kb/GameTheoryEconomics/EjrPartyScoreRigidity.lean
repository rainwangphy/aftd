import AFTD.Prelude
import AFTD.Kb.GameTheoryEconomics.EjrPartyScoreTrade
import AFTD.Kb.GameTheoryEconomics.EjrPartyReachable

/-!
# ejr_party_score_rigidity

Topic: social_choice   Node: 115c9e86ada5

Provenance: helper lemma. IN-3681, OP-22, arXiv:2007.01795 §7.1 Q2. AFTD ejr_reachable_pav_stuck excludes the harmonic score after requiring prior EJR prefixes. Compare arXiv:1407.8269 Theorem 10 for unconstrained harmonic maximization and arXiv:2302.01989 Proposition 8 for adjacent EJR committees. Here any common real-valued score is tested only over reachable prefixes.

Suppose that on every positive-voter profile with any two ballots equal or disjoint, at each k below the candidate count, every reachable size-k committee is weakly outscored by some size-k EJR committee that extends to an EJR committee at size k+1. Score is the sum over voters of f of their number of approved winners. Then for every natural r, f(r) equals f(0) plus (f(1)−f(0)) times the harmonic number of order r.
-/

namespace EJRReach
open Finset

def advances (f : ℕ → ℝ) : Prop :=
  ∀ {n m k : ℕ} (A : Fin n → Finset (Fin m)), 0 < n → k < m → lists A →
    ∀ W, reached A k W → ∃ X, extendsAt A k X ∧ value f A W ≤ value f A X

lemma compare_rates (f : ℕ → ℝ) (h : advances f) (i j : ℕ) :
    ((j:ℝ)+1)*(f (j+1)-f j) ≤ ((i:ℝ)+1)*(f (i+1)-f i) := by
  by_contra! bad
  let d := ((j:ℝ)+1)*(f (j+1)-f j) - ((i:ℝ)+1)*(f (i+1)-f i)
  have pd : 0 < d := sub_pos.mpr bad
  obtain ⟨s,hs⟩ := exists_nat_gt ((f (j+1)-f j)/d)
  have less : f (j+1)-f j < (s:ℝ)*d := (div_lt_iff₀ pd).mp hs
  have more : f (j+1)-f j < ((s:ℝ)+2)*d := by nlinarith only [pd,less]
  have lt : (((s+1+1)*(i+1):ℕ):ℝ) * (f (i+1)-f i) <
      (((s+1+1)*j+(s+1):ℕ):ℝ) * (f (j+1)-f j) := by
    push_cast
    unfold d at more
    linarith only [more]
  obtain ⟨n,m,k,A,W,hn,km,li,hw,lose⟩ := ejr_party_score_trade f i j (s+1) (by omega) lt
  obtain ⟨X,next,win⟩ := h A hn km li W hw
  exact (lose X next).not_ge win

end EJRReach

open EJRReach

theorem ejr_party_score_rigidity (f : ℕ → ℝ) (h : advances f) (r : ℕ) :
    f r = f 0 + (f 1 - f 0)*(harmonic r:ℝ) := by
  induction r with
  | zero => simp
  | succ r ih =>
    have z := le_antisymm (compare_rates f h 0 r) (compare_rates f h r 0)
    norm_num only [Nat.cast_zero,zero_add,one_mul] at z
    rw [harmonic_succ]
    push_cast
    have p : 0 < (r:ℝ)+1 := by positivity
    have e : f (r+1)-f r = (f 1-f 0) * ((r:ℝ)+1)⁻¹ := by
      rw [← div_eq_mul_inv,eq_div_iff p.ne',mul_comm]
      exact z
    linarith
