import AFTD.Prelude
import AFTD.Kb.Tcs.Op3412BinomialSupportCount
import AFTD.Kb.Tcs.Op3412CountViaSupports
import AFTD.Kb.Tcs.AlternatingTransitiveCount
import AFTD.Kb.Tcs.DigraphIsTournament
import AFTD.Kb.Tcs.Op3412SkewSupportPartition
import AFTD.Kb.Tcs.IsAlternatingTransitiveSet

/-!
# op3412_sharp_all_tournaments

Topic: combinatorics   Node: 2673364ce435

Provenance: original. Related work: OP-3412, arXiv:2612.14000 Question 9.2(b). Exact finite strengthening of the limiting bound and extension of op3412_sharp_mono_transitive to all tournaments.

For every natural n and m with m ≥ 1, every tournament T on Fin n and every Boolean vertex colouring c, the number of alternating transitive m-subsets is at most the sum of the binomial coefficients with lower index m and upper indices floor((n+m)/2) and floor((n+m−1)/2).
-/

theorem op3412_sharp_all_tournaments {n m : ℕ} (hm : 1 ≤ m)
    (T : Digraph (Fin n)) (ht : digraph_is_tournament T) (c : Fin n → Bool) :
    alternating_transitive_count T c m ≤
      ((n+m)/2).choose m + ((n+m-1)/2).choose m := by
  classical
  apply op3412_binomial_support_count hm T ht c
  intro X hx
  obtain ⟨h,b,hb⟩ := AltGame.hit m T ht c hm X (Finset.mem_filter.mp hx).2
  exact ⟨h,b,hb.2.1⟩
