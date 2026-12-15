import AFTD.Prelude
import AFTD.Kb.Physics.SpringChainFluxPolynomial
import AFTD.Kb.Physics.SymmetricSpringChainSpectrumUnique

/-!
# spring_chain_two_mode_prefix

Topic: classical_mechanics   Node: 1788403a4969

Provenance: helper lemma. OP-3551. AFTD question motivated by the inverse construction in arXiv:2008.01685, Sections III–V. Local stability for the odd-gap free chain.

Let V give spectral data at squared frequencies x for a free chain with masses m and springs k. For any spring index i and modes j,l, (xⱼ−xₗ) times the mass-weighted overlap of these modes on sites through i is kᵢ times vᵢⱼvᵢ₊₁,ₗ−vᵢ₊₁,ⱼvᵢₗ, with the whole difference multiplied by kᵢ.
-/

theorem spring_chain_two_mode_prefix {n : ℕ}
    {x m : Fin (n+1) → ℝ} {k : Fin n → ℝ}
    (V : CradleCuts.Spectral x m k) (i : Fin n) (j l : Fin (n+1)) :
    (x j-x l)*(∑ a ∈ CradleScale.pre i.castSucc, m a*V.v a j*V.v a l) =
      k i*(V.v i.castSucc j*V.v i.succ l-V.v i.succ j*V.v i.castSucc l) := by
  have h_prefix : ∀ r : Fin (n+1),
      (x j - x l) * (∑ a ∈ CradleScale.pre r, m a * V.v a j * V.v a l) =
        x j * (∑ a ∈ CradleScale.pre r, m a * V.v a j) * V.v r l -
        x l * (∑ a ∈ CradleScale.pre r, m a * V.v a l) * V.v r j := by
    intro r
    induction' r using Fin.induction with t ht
    · have h0 : CradleScale.pre (0 : Fin (n+1)) = {0} := by
        ext a
        simp only [CradleScale.pre, Finset.mem_filter, Finset.mem_univ, true_and,
          Finset.mem_singleton]
        exact Fin.le_zero_iff
      rw [h0, Finset.sum_singleton, Finset.sum_singleton, Finset.sum_singleton]
      rw [V.init j, V.init l]
      ring
    · have h_ins : CradleScale.pre t.succ = insert t.succ (CradleScale.pre t.castSucc) := by
        ext a
        simp only [CradleScale.pre, Finset.mem_filter, Finset.mem_univ, true_and,
          Finset.mem_insert]
        have h1 : (a = t.succ) ↔ (a.val = t.val + 1) := by
          constructor
          · rintro rfl; rfl
          · intro h; ext; exact h
        have h2 : (a ≤ t.succ) ↔ (a.val ≤ t.val + 1) := Iff.rfl
        have h3 : (a ≤ t.castSucc) ↔ (a.val ≤ t.val) := Iff.rfl
        rw [h1, h2, h3]
        omega
      have h_not : t.succ ∉ CradleScale.pre t.castSucc := by
        simp only [CradleScale.pre, Finset.mem_filter, Finset.mem_univ, true_and]
        intro h
        have : t.succ.val ≤ t.castSucc.val := h
        rw [Fin.val_succ, Fin.val_castSucc] at this
        omega
      have sum_succ (f : Fin (n + 1) → ℝ) :
          ∑ a ∈ CradleScale.pre t.succ, f a = f t.succ + ∑ a ∈ CradleScale.pre t.castSucc, f a := by
        rw [h_ins, Finset.sum_insert h_not]
      have hflux_j := CradleScale.flux V t j
      have hflux_l := CradleScale.flux V t l
      dsimp [CradleScale.F] at hflux_j hflux_l
      rw [sum_succ, sum_succ, sum_succ]
      linear_combination
        ht +
        (V.v t.castSucc l - V.v t.succ l) * hflux_j -
        (V.v t.castSucc j - V.v t.succ j) * hflux_l
  have hi := h_prefix i.castSucc
  have hflux_j := CradleScale.flux V i j
  have hflux_l := CradleScale.flux V i l
  dsimp [CradleScale.F] at hflux_j hflux_l
  linear_combination
    hi +
    V.v i.castSucc l * hflux_j -
    V.v i.castSucc j * hflux_l
