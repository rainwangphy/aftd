import AFTD.Prelude
import AFTD.Kb.Tcs.PbtFreshPgm
import AFTD.Kb.Tcs.PbtPortSignal
import AFTD.Kb.Tcs.BellProj
import AFTD.Kb.Physics.LinearPMapIsSelfAdjointSmul

/-!
# pbt_fresh_pgm_valid

Topic: quantum   Node: 1881aa32afbb

Provenance: helper lemma. OP-4840, validation of the measurement in arXiv:2612.48981 §VII.5 and Appendix E.1 in arbitrary dimension.

For a positive port count the fresh-pair effects are positive semidefinite and sum to the identity, including on the kernel of the signal sum.
-/

open scoped MatrixOrder ComplexOrder Matrix Kronecker

theorem pbt_port_signal_pos {n d : ℕ} (j : Fin n) : (pbt_port_signal n d j).PosSemidef := by
  let v := fun x : Fin d × Fin d => if x.1 = x.2 then (1 : ℂ) else 0
  have bell : (bell_proj d).PosSemidef := by
    have eq : bell_proj d = (d : ℂ)⁻¹ • Matrix.vecMulVec v (star v) := by
      ext ⟨a,b⟩ ⟨c,e⟩
      by_cases ab : a = b <;> by_cases ce : c = e <;>
        simp [bell_proj, Matrix.vecMulVec, v, ab, ce, Matrix.smul_apply]
    rw [eq]
    exact (Matrix.posSemidef_vecMulVec_self_star v).smul (by positivity)
  exact (bell.kronecker Matrix.PosSemidef.one).submatrix _

theorem pbt_fresh_pgm_valid {n d : ℕ} (hn : 0 < n) :
    (∀ j, (pbt_fresh_pgm n d j).PosSemidef) ∧ ∑ j, pbt_fresh_pgm n d j = 1 := by
  let S := ∑ k, pbt_port_signal n d k
  let f := fun x : ℝ => (Real.sqrt x)⁻¹
  let B := cfc f S
  have hS : S.PosSemidef := Matrix.posSemidef_sum _ (fun k _ => pbt_port_signal_pos k)
  have hB : Bᴴ = B := (show IsSelfAdjoint B from cfc_predicate f S)
  have cont (g : ℝ → ℝ) : ContinuousOn g (spectrum ℝ S) :=
    (Set.toFinite _).continuousOn _
  have hK : (1 - B * S * B).PosSemidef := by
    have eq : cfc (fun x => f x * x * f x) S = B * S * B := by
      rw [cfc_mul (fun x => f x * x) f S (cont _) (cont _),
        cfc_mul f (fun x => x) S (cont _) (cont _), cfc_id' ℝ S hS.isHermitian.isSelfAdjoint]
    rw [← eq, ← Matrix.nonneg_iff_posSemidef, sub_nonneg]
    apply cfc_le_one
    intro x _
    dsimp only [f]
    by_cases h : 0 < x
    · have hx := Real.sqrt_pos.mpr h
      field_simp
      nlinarith [Real.sq_sqrt h.le]
    · simp [Real.sqrt_eq_zero_of_nonpos (le_of_not_gt h)]
  constructor
  · intro j
    have h := (pbt_port_signal_pos (d := d) j).mul_mul_conjTranspose_same B
    rw [hB] at h
    exact h.add (hK.smul (show (0 : ℂ) ≤ (n : ℂ)⁻¹ by positivity))
  · have nn : (n : ℂ) ≠ 0 := by exact_mod_cast hn.ne'
    change ∑ j, (B * pbt_port_signal n d j * B + (n : ℂ)⁻¹ • (1 - B * S * B)) = 1
    rw [Finset.sum_add_distrib, ← Matrix.sum_mul, ← Matrix.mul_sum, Finset.sum_const,
      Finset.card_univ, Fintype.card_fin, ← Nat.cast_smul_eq_nsmul ℂ, smul_inv_smul₀ nn]
    change B * S * B + (1 - B * S * B) = 1
    abel
