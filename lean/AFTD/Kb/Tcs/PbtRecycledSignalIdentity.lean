import AFTD.Prelude
import AFTD.Kb.Tcs.PbtRecycledSignal
import AFTD.Kb.Tcs.PbtPortSignal

/-!
# pbt_recycled_signal_identity

Topic: quantum   Node: 9bfdc1b62827

Provenance: helper lemma. OP-4840, check of the contraction and the power of d in pbt_recycled_signal.

For positive d, the identity first operator gives precisely the original signal at each retained port.
-/

open scoped MatrixOrder ComplexOrder Matrix

theorem pbt_recycled_signal_identity {n d : ℕ} (hd : 0 < d) (j : Fin n) :
    pbt_recycled_signal (1 : PbtOp (n+1) d) j = pbt_port_signal n d j := by
  have blocks (a b : Fin d × Fin d) :
      pbt_block (1 : PbtOp (n+1) d) a b = if a = b then 1 else 0 := by
    ext ⟨x,c⟩ ⟨y,e⟩
    have eq : (Fin.cons a.1 x : Fin (n+1) → Fin d) = Fin.cons b.1 y ↔ a.1 = b.1 ∧ x = y := by
      constructor
      · intro h
        exact ⟨by simpa using congrFun h 0, funext fun i => by simpa using congrFun h i.succ⟩
      · rintro ⟨h,rfl⟩
        rw [h]
    simp only [pbt_block, Matrix.of_apply, Matrix.one_apply, Prod.mk.injEq, eq, Matrix.ite_apply,
      Matrix.zero_apply, show a = b ↔ a.1 = b.1 ∧ a.2 = b.2 from Prod.ext_iff]
    split_ifs <;> first | rfl | tauto
  have hd' : (d : ℂ)^2 ≠ 0 := by exact pow_ne_zero _ (by exact_mod_cast hd.ne')
  have line (a : Fin d × Fin d) :
      (∑ b, pbt_block (1 : PbtOp (n+1) d) a b * pbt_port_signal n d j *
      (pbt_block (1 : PbtOp (n+1) d) a b)ᴴ) = pbt_port_signal n d j := by
    rw [Finset.sum_eq_single a]
    · simp [blocks]
    · intro b _ h
      simp [blocks,Ne.symm h]
    · simp
  unfold pbt_recycled_signal
  simp only [line, Finset.sum_const, Finset.card_univ, Fintype.card_prod, Fintype.card_fin]
  rw [← Nat.cast_smul_eq_nsmul ℂ, Nat.cast_mul, ← pow_two, inv_smul_smul₀ hd']
