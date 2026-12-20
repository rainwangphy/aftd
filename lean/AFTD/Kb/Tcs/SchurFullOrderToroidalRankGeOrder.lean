import AFTD.Prelude
import AFTD.Kb.Tcs.ToroidalRank
import AFTD.Kb.Tcs.IsToroidal

/-!
# schur_full_order_toroidal_rank_ge_order

Topic: quantum   Node: 7b02c5e070eb

Provenance: original. Related work: arXiv:2003.14405

For every natural number n with n > 0, every positive definite complex n by n correlation matrix C with diagonal entries equal to 1 that is toroidal has toroidal rank at least n.
-/

open scoped ComplexOrder BigOperators in
/-- Every positive definite toroidal correlation matrix of order n has toroidal rank at least n. -/
theorem schur_full_order_toroidal_rank_ge_order (n : ℕ) (hn : 0 < n) (C : Matrix (Fin n) (Fin n) ℂ)
    (hdef : C.PosDef) (hdiag : ∀ i, C i i = 1) (htor : is_toroidal C) :
    n ≤ toroidal_rank C := by
  have _ := hn
  have _ := hdiag
  have hmem : toroidal_rank C ∈ {N : ℕ | ∃ (p : Fin N → ℝ) (u : Fin N → Fin n → ℂ),
      (∀ j, 0 < p j) ∧ (∑ j, p j = 1) ∧ (∀ j k, ‖u j k‖ = 1) ∧
      C = ∑ j, (p j : ℂ) • Matrix.vecMulVec (u j) (star (u j))} :=
    Nat.sInf_mem htor
  rcases hmem with ⟨p, u, hp, hsum, hu, hC⟩
  by_contra! hlt
  let f : (Fin n → ℂ) →ₗ[ℂ] (Fin (toroidal_rank C) → ℂ) := {
    toFun := fun x j => dotProduct (star (u j)) x
    map_add' := by
      intro x y
      ext j
      simp [dotProduct_add]
    map_smul' := by
      intro c x
      ext j
      simp [dotProduct_smul]
  }
  have hdim : Module.finrank ℂ (Fin (toroidal_rank C) → ℂ) < Module.finrank ℂ (Fin n → ℂ) := by
    simp [hlt]
  have hker : f.ker ≠ ⊥ := LinearMap.ker_ne_bot_of_finrank_lt hdim
  rw [Submodule.ne_bot_iff] at hker
  rcases hker with ⟨x, hxmem, hxne⟩
  have hdot : ∀ j, dotProduct (star (u j)) x = 0 := by
    intro j
    have h0 : f x = 0 := LinearMap.mem_ker.mp hxmem
    exact congr_fun h0 j
  have hCx : Matrix.mulVec C x = 0 := by
    rw [hC]
    simp only [Matrix.sum_mulVec, Matrix.smul_mulVec, Matrix.vecMulVec_mulVec]
    have : ∀ j, (p j : ℂ) • dotProduct (star (u j)) x • u j = 0 := by
      intro j
      rw [hdot j, zero_smul, smul_zero]
    simp [this]
  have hpos : 0 < dotProduct (star x) (Matrix.mulVec C x) :=
    (Matrix.posDef_iff_dotProduct_mulVec.mp hdef).2 hxne
  rw [hCx, dotProduct_zero] at hpos
  exact lt_irrefl 0 hpos
