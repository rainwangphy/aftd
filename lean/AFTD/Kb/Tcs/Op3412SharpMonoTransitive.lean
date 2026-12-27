import AFTD.Prelude
import AFTD.Kb.Tcs.Op3412RankPathsBinomial
import AFTD.Kb.Tcs.Op3412Schedule
import AFTD.Kb.Tcs.Op3412CountLePaths
import AFTD.Kb.Tcs.Op3412Tick
import AFTD.Kb.Tcs.DigraphIsTournament
import AFTD.Kb.Tcs.AlternatingTransitiveCount

/-!
# op3412_sharp_mono_transitive

Topic: combinatorics   Node: 746a66b616d2

Provenance: original. Related work: OP-3412, arXiv:2612.14000 Question 9.2(b). Exact finite upper bound for arbitrary cross orientations with each colour class transitive.

For all natural numbers n and positive integers m, all tournaments T on Fin n, all colourings c of their vertices by Bool, and all maps r from Fin n to the natural numbers such that every directed arc between vertices of equal colour strictly increases r, the number of alternating transitive m-sets is at most the sum of the binomial coefficients choose(floor((n+m)/2),m) and choose(floor((n+m−1)/2),m).
-/

theorem op3412_sharp_mono_transitive {n : ℕ} (m : ℕ) (hm : 1 ≤ m)
    (T : Digraph (Fin n)) (ht : digraph_is_tournament T) (c : Fin n → Bool)
    (r : Fin n → ℕ) (hr : ∀ x y, c x = c y → T.Adj x y → r x < r y) :
    alternating_transitive_count T c m ≤
      ((n+m)/2).choose m + ((n+m-1)/2).choose m := by
  obtain ⟨a,l,ha,he,hs,hl,hdeg,hb⟩ := op3412_schedule T ht c r hr
  exact (op3412_count_le_paths m hm T c a l ha he hs).trans
    (op3412_rank_paths_binomial m hm c a l hl hdeg hb)
