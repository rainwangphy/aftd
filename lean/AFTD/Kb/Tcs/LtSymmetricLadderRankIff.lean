import AFTD.Prelude
import AFTD.Kb.Tcs.SymmetricLadderRank
import AFTD.Kb.Tcs.HasSymmetricLadder

/-!
# lt_symmetric_ladder_rank_iff

Topic: learning   Node: e946422ac332

Provenance: helper lemma. arXiv:2612.17912 Definition 2.8(2)

The symmetric ladder rank ℓ₀(B) is strictly greater than n if and only if there exists an integer m > n such that B contains the leaves of a symmetric m-ladder.
-/

/-- The symmetric ladder rank ℓ₀(B) is strictly greater than n if and only if B contains the leaves of a symmetric ladder of length strictly greater than n. -/
theorem lt_symmetric_ladder_rank_iff {U V : Type*} (E : U → V → Prop) (B : Set V) (n : ℕ) :
    (n : ℕ∞) < symmetric_ladder_rank E B ↔ ∃ m > n, has_symmetric_ladder E B m := by
  unfold symmetric_ladder_rank
  simp_rw [lt_iSup_iff, Nat.cast_lt]
  constructor <;> rintro ⟨m, h1, h2⟩ <;> exact ⟨m, h2, h1⟩
