import AFTD.Prelude
import AFTD.Kb.Tcs.HiltonMilnerShellBound

/-!
# erdos_frankl_hm_envelope

Topic: combinatorics   Node: cd4b123dbf8b

Provenance: formalization of a published result. Source: arXiv:2612.29659, Section 1

The Erdős-Frankl noncanonical cube Hilton-Milner envelope for ambient dimension n, intersection threshold t, and multiplicity r is the maximum of hilton_milner_shell_bound n t r i over all shell indices 1 ≤ i ≤ ⌊(d - 1) / r⌋, where d = n - t.
-/

/-- The noncanonical Hilton-Milner envelope on the Boolean cube, maximizing the shell bound over 1 ≤ i ≤ (d - 1) / r. -/
def erdos_frankl_hm_envelope (n t r : ℕ) : ℕ := let d := n - t
  (Finset.Icc 1 ((d - 1) / r)).sup (fun i => hilton_milner_shell_bound n t r i)
