import AFTD.Prelude
import AFTD.Kb.Tcs.Op3412Terminal
import AFTD.Kb.Tcs.Op3412ScheduledPathBound
import AFTD.Kb.Tcs.Op3412CountLePaths
import AFTD.Kb.Tcs.Op3412Schedule
import AFTD.Kb.GameTheoryEconomics.LinearOrderToTotalPreorder
import AFTD.Kb.Tcs.Op3412Diff
import AFTD.Kb.GameTheoryEconomics.TotalPreorder
import AFTD.Kb.Tcs.DigraphIsTournament
import AFTD.Kb.Tcs.AlternatingTransitiveCount
import AFTD.Kb.Tcs.Op3412Tick

/-!
# op3412_count_mono_transitive

Topic: combinatorics   Node: 1b95916f68d3

Provenance: original. Related work: OP-3412, arXiv:2612.14000 Question 9.2(b). Finite bound with transitive colour classes, with arbitrary cross-colour orientations.

For all natural n and positive m, let T be a tournament on Fin n, let c be any colouring by Bool, and let r be any natural-valued rank on the vertices such that every arc between vertices of equal colour strictly increases r. Then 2^(m−1) times m factorial times the number of alternating transitive m-sets in T with colouring c is at most n^m.
-/

theorem op3412_count_mono_transitive {n : ℕ} (m : ℕ) (hm : 1 ≤ m)
    (T : Digraph (Fin n)) (ht : digraph_is_tournament T) (c : Fin n → Bool)
    (r : Fin n → ℕ) (hr : ∀ x y, c x = c y → T.Adj x y → r x < r y) :
    2^(m-1) * m.factorial * alternating_transitive_count T c m ≤ n^m := by
  obtain ⟨a,l,ha,he,hs,hl,hdeg,hb⟩ := op3412_schedule T ht c r hr
  let t := fun i => a i + (l.filter (fun e => decide (e.1 = i ∨ e.2 = i))).length
  have hu := (op3412_scheduled_path_bound m ((n : ℤ)-1) a l hl).trans
    (op3412_terminal m c a t (fun i => congrArg (a i + ·) (hdeg i)) hb)
  have hc := op3412_count_le_paths m hm T c a l ha he hs
  have hbnd : 2^(m+1) * (m.factorial : ℤ) * (alternating_transitive_count T c m : ℤ) ≤
      4*(n : ℤ)^m :=
    le_trans (mul_le_mul_of_nonneg_left (Int.ofNat_le.mpr hc) (by positivity)) hu
  rw [show m+1 = (m-1)+2 by omega, pow_add] at hbnd
  have h : (2 : ℤ)^(m-1) * m.factorial * (alternating_transitive_count T c m : ℤ) ≤ (n : ℤ)^m := by
    linarith only [hbnd]
  exact_mod_cast h
