import AFTD.Prelude
import AFTD.Kb.GameTheoryEconomics.EfxPriorityDoubleInsertion
import AFTD.Kb.GameTheoryEconomics.EfxRegularVacancyMaximal
import AFTD.Kb.GameTheoryEconomics.IsPartialAllocation
import AFTD.Kb.GameTheoryEconomics.EfxCyclicOfferDecomposition

/-!
# efx_cyclic_duo

Topic: fair_division   Node: 1efc6aa560ce

Provenance: helper lemma. OP-7, IN-3667, line 3. Three alternatives found from the mixed-core example in experiments 96162 and 96172. Compare arXiv:2102.10654, Sections 3–4.

In a partial EFX assignment with positive additive values, suppose two distinct agents can both strictly gain from disjoint new seats, disjoint also from all the unchanged seats. If each new seat passes all other agents’ deletion tests at their old utilities, there is a partial EFX assignment with a nonempty change and strict gains on every changed row.
-/

open Finset EfxReach EfxPriorityPool

theorem efx_cyclic_duo {n m : ℕ} {u : Fin n → Fin m → ℝ} {X : Table n m}
    (hu : ∀ i g, 0 < u i g) (hx : pass u X) {r s : Fin n} (rs : r ≠ s)
    {A B : Bag m} (ab : Disjoint A B)
    (da : ∀ j, j ≠ r → j ≠ s → Disjoint A (X j))
    (db : ∀ j, j ≠ r → j ≠ s → Disjoint B (X j))
    (wa : win u X r A) (wb : win u X s B)
    (ta : ∀ i, i ≠ r → ∀ g ∈ A, EfxPriorityPool.val u i (A.erase g) ≤ own u X i)
    (tb : ∀ i, i ≠ s → ∀ g ∈ B, EfxPriorityPool.val u i (B.erase g) ≤ own u X i) :
    ∃ Z, pass u Z ∧ (∀ i, Z i = X i ∨ win u X i (Z i)) ∧
      ∃ i, win u X i (Z i) := by
  let Z (i : Fin n) := if i = r then A else if i = s then B else X i
  have zr : Z r = A := if_pos rfl
  have zs : Z s = B := by simp [Z,rs.symm]
  have keep (i) (ir : i ≠ r) (is' : i ≠ s) : Z i = X i := by simp [Z,ir,is']
  have gain (i) : Z i = X i ∨ win u X i (Z i) := by
    by_cases ir : i = r
    · subst i; rw [zr]; exact Or.inr wa
    by_cases is' : i = s
    · subst i; rw [zs]; exact Or.inr wb
    exact Or.inl (keep i ir is')
  have up (i) : own u X i ≤ EfxPriorityPool.val u i (Z i) := by
    rcases gain i with eq|w
    · rw [eq]
    exact w.le
  refine ⟨Z,⟨?_,?_⟩,gain,r,by rw [zr]; exact wa⟩
  · have sepA (j) (jr : j ≠ r) : Disjoint A (Z j) := by
      by_cases js : j = s
      · subst j; rw [zs]; exact ab
      rw [keep j jr js]; exact da j jr js
    have sepB (j) (js : j ≠ s) : Disjoint B (Z j) := by
      by_cases jr : j = r
      · subst j; rw [zr]; exact ab.symm
      rw [keep j jr js]; exact db j jr js
    intro i j ne
    by_cases ir : i = r
    · subst i; rw [zr]; exact sepA j ne.symm
    by_cases jr : j = r
    · subst j; rw [zr]; exact (sepA i ne).symm
    by_cases is' : i = s
    · subst i; rw [zs]; exact sepB j ne.symm
    by_cases js : j = s
    · subst j; rw [zs]; exact (sepB i ne).symm
    rw [keep i ir is',keep j jr js]
    exact hx.1 i j ne
  intro i j g hg
  by_cases ij : i = j
  · subst j; exact EfxRot.mono hu i (erase_subset _ _)
  apply le_trans _ (up i)
  by_cases jr : j = r
  · subst j; rw [zr] at hg ⊢; exact ta i ij g hg
  by_cases js : j = s
  · subst j; rw [zs] at hg ⊢; exact tb i ij g hg
  rw [keep j jr js] at hg ⊢
  exact hx.2 i j g hg
