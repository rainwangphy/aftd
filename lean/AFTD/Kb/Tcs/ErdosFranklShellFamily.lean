import AFTD.Prelude
import AFTD.Kb.Tcs.ErdosFranklShellMissingFamily

/-!
# erdos_frankl_shell_family

Topic: combinatorics   Node: ffe6e98b62c5

Provenance: helper lemma. step towards op_4105_erdos_frankl_cube_hilton_milner_maximum

The Erdős–Frankl Hilton–Milner shell family of index i: the family of all subsets A ⊆ Fin n whose missing part M \ A belongs to the missing-set family erdos_frankl_shell_missing_family i M S p.
-/

/-- The Erdős–Frankl Hilton–Milner shell family: all A ⊆ Fin n with M \ A in the missing-set family. -/
def erdos_frankl_shell_family {n : ℕ} (i : ℕ) (M S : Finset (Fin n)) (p : Fin n) :
    Finset (Finset (Fin n)) := Finset.univ.filter (fun A => M \ A ∈ erdos_frankl_shell_missing_family i M S p)
