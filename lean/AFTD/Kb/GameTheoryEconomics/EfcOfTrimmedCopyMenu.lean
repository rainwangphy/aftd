import AFTD.Prelude
import AFTD.Kb.GameTheoryEconomics.AllocationIsEfc
import AFTD.Kb.GameTheoryEconomics.AllocationIsEnvyFreeable
import AFTD.Kb.GameTheoryEconomics.AllocationBundle
import AFTD.Kb.GameTheoryEconomics.IsMonotoneValuation
import AFTD.Kb.GameTheoryEconomics.CommonRankBelowTopEfxEnvyFreeable

/-!
# efc_of_trimmed_copy_menu

Topic: fair_division   Node: 36e77d1784ce

Provenance: helper lemma. OP-4563, IN-3510, related to arXiv:2610.14994. Reduction of the main question to the one-copy welfare test.

If every normalized monotone profile for a positive number of agents has a menu meeting the one-copy welfare test with deletion budget two, then some absolute budget works for EF up to that budget and simultaneous envy-freeability on all such profiles.
-/

open Finset in
/-- If every normalized monotone profile for a positive number of agents has a menu meeting the one-copy welfare test with deletion budget two, then some absolute budget works for EF up to that budget and simultaneous envy-freeability on all such profiles. -/
theorem efc_of_trimmed_copy_menu (h : ∀ (n : ℕ), 0 < n → ∀ (m : ℕ) (v : Fin n → Finset (Fin m) → ℝ),
      (∀ i, v i ∅ = 0 ∧ is_monotone_valuation (v i)) →
      ∃ A : Fin m → Fin n, ∀ (π : Equiv.Perm (Fin n)) (i j : Fin n),
        ∃ R ⊆ allocation_bundle A j, R.card ≤ 2 ∧ ∃ σ : Equiv.Perm (Fin n),
          (∑ h ∈ univ.erase i, v h (allocation_bundle A (π h))) +
              v i (allocation_bundle A j \ R) ≤
            ∑ h, v h (allocation_bundle A (σ h))) :
    ∃ c : ℕ, ∀ (n : ℕ), 0 < n → ∀ (m : ℕ) (v : Fin n → Finset (Fin m) → ℝ),
      (∀ i, v i ∅ = 0 ∧ is_monotone_valuation (v i)) →
      ∃ A : Fin m → Fin n, allocation_is_efc c v A ∧ allocation_is_envy_freeable v A := by
  classical
  refine ⟨2,?_⟩
  intro n hn m v hv
  obtain ⟨A,good⟩ := h n hn m v hv
  obtain ⟨π,p,lo,support⟩ := PersonalTop.reassign A v
  have optimal (σ : Equiv.Perm (Fin n)) :
      (∑ l, v l (allocation_bundle A (σ l))) ≤ ∑ l, v l (allocation_bundle A (π l)) := by
    let τ := σ.trans π.symm
    have e (l) : π (τ l) = σ l := π.apply_symm_apply _
    have q := sum_le_sum (s := univ) (fun i _ => support i (τ i))
    simp only [e,sum_add_distrib,Equiv.sum_comp τ p] at q
    linarith
  let B (x : Fin m) := π.symm (A x)
  have eq (i) : allocation_bundle B i = allocation_bundle A (π i) := by
    ext x
    simp [allocation_bundle,B,Equiv.symm_apply_eq]
  refine ⟨B,?_,p,lo,?_⟩
  · intro i j
    obtain ⟨R,r,t,σ,b⟩ := good π i (π j)
    have u := b.trans (optimal σ)
    conv_rhs at u => rw [← sum_erase_add _ _ (mem_univ i)]
    rw [eq,eq]
    exact ⟨R,r,t,le_of_add_le_add_left u⟩
  intro i j
  rw [eq,eq]
  exact support i j
