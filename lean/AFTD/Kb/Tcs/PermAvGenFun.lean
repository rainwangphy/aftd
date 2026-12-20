import AFTD.Prelude
import AFTD.Kb.Tcs.PermAvCount

/-!
# perm_av_gen_fun

Topic: combinatorics   Node: caae4a66ecba

Provenance: formalization of a published result. Source: arXiv:2612.26975

The ordinary generating function in PowerSeries ℝ of permutations avoiding a pattern p of Fin k, whose coefficient at degree n is the number of p-avoiding permutations of Fin n cast to ℝ.
-/

/-- The ordinary generating function for permutations avoiding pattern p, with real coefficients. -/
noncomputable def perm_av_gen_fun {k : ℕ} (p : Equiv.Perm (Fin k)) : PowerSeries ℝ := PowerSeries.mk (fun n => (perm_av_count p n : ℝ))
