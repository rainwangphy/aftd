import AFTD.Prelude

/-!
# erdos_frankl_shell_missing_family

Topic: combinatorics   Node: a34ded659b15

Provenance: helper lemma. step towards op_4105_erdos_frankl_cube_hilton_milner_maximum

The missing-set family of the Erdős–Frankl Hilton–Milner shell of index i on the finite set M ⊆ Fin n, with distinguished (i+1)-element set S and point p: all subsets D ⊆ M of size at most i, together with S itself, together with all (i+1)-subsets D ⊆ M that contain p and meet S.
-/

/-- Missing-set family of the Erdős–Frankl Hilton–Milner shell: subsets of M of size ≤ i, the set S, and (i+1)-subsets of M containing p and meeting S. -/
def erdos_frankl_shell_missing_family {n : ℕ} (i : ℕ) (M S : Finset (Fin n)) (p : Fin n) :
    Finset (Finset (Fin n)) := M.powerset.filter (fun D => D.card ≤ i) ∪ {S} ∪
    M.powerset.filter (fun D => D.card = i + 1 ∧ p ∈ D ∧ (D ∩ S).Nonempty)
