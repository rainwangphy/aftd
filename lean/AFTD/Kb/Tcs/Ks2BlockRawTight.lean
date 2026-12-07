import AFTD.Prelude
import AFTD.Kb.Tcs.BooleanAnalysisBoolCube
import AFTD.Kb.Tcs.Ks2BlockRawSignedSum
import AFTD.Kb.Tcs.Ks2CubeBasisOrthogonal
import AFTD.Kb.Tcs.Ks2EmbedBasisFacts
import AFTD.Kb.Tcs.Ks2HypergraphBlockCompleteness
import AFTD.Kb.Tcs.Ks2HypergraphBlockSoundness
import AFTD.Kb.Tcs.Ks2InstanceOuter
import AFTD.Kb.Tcs.Ks2PaperGapParameters
import AFTD.Kb.Tcs.Ks2PhaseWireCorrect
import AFTD.Kb.Tcs.Ks2RectBlockColumns

/-!
# ks2_block_raw_tight

Topic: np_completeness   Node: e42f5af28023

Provenance: helper lemma. arXiv:2611.27740, Theorem 3.1 and Lemmas 3.1–3.5. Semantic construction of the real repeated frame. The binary-cube orthogonality step uses the existing BooleanAnalysis.sum_chiS_mul_eq theorem.

When the number of incident vertex blocks plus the number of auxiliary indicators at each coordinate is r+2, the sum of the native encoded outer products in the constructed repeated frame is the identity.
-/

open Finset
open scoped BigOperators Matrix.Norms.L2Operator

theorem ks2_block_raw_tight {V : Type*} [Fintype V] [DecidableEq V] {d : ℕ}
    (r : ℕ) (k : V → ℕ) (m : Fin d → ℕ) (S : V → Finset (Fin d))
    (e : ∀ v, S v ≃ BooleanAnalysis.BoolCube (k v))
    (hc : ∀ j, (univ.filter (fun v => j ∈ S v)).card + m j = r+2) :
    (∑ x, ks2_instance_outer d (ks2_ternary_entry (ks2_block_raw r k m S e x))) = 1 := by
  have hz := ks2_block_raw_signed_sum r k m S e (fun _ => 1)
  simp only [Complex.ofReal_one, one_smul] at hz
  rw [hz]
  ext i j
  simp only [ks2_blocks_assembled, ks2_signed_block_const,one_mul, sum_const, card_univ, Fintype.card_fin,
    nsmul_eq_mul,mul_one]
  simp_rw [(fun v => (ks2_embed_basis_facts (S v) (e v) (ks2_cube_basis (k v))
    (ks2_cube_basis_orthogonal (k v)).2.1 (ks2_cube_basis_orthogonal (k v)).1).2)]
  by_cases h : i=j
  · subst j
    simp only [Matrix.diagonal_apply_eq,if_pos rfl, Matrix.one_apply_eq,← sum_filter,sum_const, nsmul_eq_mul,mul_one]
    norm_cast
    simp only [if_true, hc i]
    simp [ks2_paper_alpha] <;> field_simp
  · simp [Matrix.diagonal_apply,Matrix.one_apply,h]
