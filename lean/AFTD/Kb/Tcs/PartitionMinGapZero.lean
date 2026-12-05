import AFTD.Prelude
import AFTD.Kb.Tcs.PartitionMinGap
import AFTD.Kb.Tcs.VectorSeqMaxEntryConstant

/-!
# partitionMinGap_zero

Topic: combinatorics   Node: 693ebf2aa097

Provenance: helper lemma. folklore

For every natural number $k$, the minimum gap (`partitionMinGap`) of the constant zero sequence on $\text{Fin } k$ is zero.
-/

/-- The constant zero partition has minimum gap zero. -/
theorem partitionMinGap_zero (k : ℕ) : partitionMinGap k (fun (_ : Fin k) => 0) = 0 := by first | exact vector_seq_max_entry_constant | (apply vector_seq_max_entry_constant <;> assumption) | (apply vector_seq_max_entry_constant <;> simp_all) | simpa using vector_seq_max_entry_constant | (simp only [partitionMinGap] at *; first | exact vector_seq_max_entry_constant | (apply vector_seq_max_entry_constant <;> assumption) | (apply vector_seq_max_entry_constant <;> simp_all) | simpa using vector_seq_max_entry_constant)
