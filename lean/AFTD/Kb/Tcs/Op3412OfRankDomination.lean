import AFTD.Prelude
import AFTD.Kb.Tcs.Op3412RankDominationAt
import AFTD.Kb.Tcs.Op3412ScheduledPathBound
import AFTD.Kb.Tcs.Op3412Terminal
import AFTD.Kb.Tcs.Op3412DensityOfCount
import AFTD.Kb.Tcs.DigraphIsTournament
import AFTD.Kb.GameTheoryEconomics.TotalPreorder
import AFTD.Kb.Tcs.AlternatingTransitiveDensity
import AFTD.Kb.Tcs.Op3412Diff
import AFTD.Kb.Tcs.Op3412Tick
import AFTD.Kb.Tcs.AlternatingTransitiveCount
import AFTD.Kb.GameTheoryEconomics.LinearOrderToTotalPreorder

/-!
# op3412_of_rank_domination

Topic: combinatorics   Node: 813fb9583c8b

Provenance: helper lemma. Auxiliary step for OP-3412, arXiv:2612.14000, Question 9.2(b).

If every two-coloured tournament and positive size admit rank domination, the limiting density bound in OP-3412 holds for every positive size.
-/

theorem op3412_of_rank_domination
    (h : ∀ (n m : ℕ), 1 ≤ m → ∀ (T : Digraph (Fin n)), digraph_is_tournament T →
      ∀ c : Fin n → Bool, op3412_rank_domination_at m T c)
    (m : ℕ) (hm : 1 ≤ m) (ε : ℝ) (he : 0 < ε) :
    ∃ N : ℕ, ∀ n : ℕ, N ≤ n → ∀ (T : Digraph (Fin n)), digraph_is_tournament T →
    ∀ c : Fin n → Bool,
      alternating_transitive_density T c m ≤ (2 : ℝ) ^ (1 - (m : ℤ)) + ε := by
  obtain ⟨N,hN⟩ := op3412_density_of_count m hm ε he
  refine ⟨N, fun n hn T ht c => hN n hn T c ?_⟩
  obtain ⟨a,l,hb,_,_,hl,hdeg,hc⟩ := h n m hm T ht c
  let t := fun i => a i + (l.filter (fun e => decide (e.1 = i ∨ e.2 = i))).length
  have hu := (op3412_scheduled_path_bound m ((n : ℤ)-1) a l hl).trans
    (op3412_terminal m c a t (fun i => congrArg (a i + ·) (hdeg i)) hb)
  have hbnd : 2^(m+1) * (m.factorial : ℤ) * (alternating_transitive_count T c m : ℤ) ≤
      4*(n : ℤ)^m :=
    le_trans (mul_le_mul_of_nonneg_left (Int.ofNat_le.mpr hc) (by positivity)) hu
  rw [show m+1 = (m-1)+2 by omega, pow_add] at hbnd
  have h : (2 : ℤ)^(m-1) * m.factorial * (alternating_transitive_count T c m : ℤ) ≤ (n : ℤ)^m := by
    linarith only [hbnd]
  exact_mod_cast h
