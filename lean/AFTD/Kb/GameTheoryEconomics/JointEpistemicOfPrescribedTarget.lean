import AFTD.Prelude
import AFTD.Kb.GameTheoryEconomics.EpistemicBlockedPair
import AFTD.Kb.GameTheoryEconomics.IsMonotoneValuation
import AFTD.Kb.GameTheoryEconomics.IsAlphaEefxBundle
import AFTD.Kb.GameTheoryEconomics.ReefxWithOnePossibleEnvy
import AFTD.Kb.GameTheoryEconomics.JointEpistemicOfEfxPartition
import AFTD.Kb.GameTheoryEconomics.IsReefxAllocation
import AFTD.Kb.GameTheoryEconomics.IsAlphaEefxAllocation
import AFTD.Kb.GameTheoryEconomics.BundleOf

/-!
# joint_epistemic_of_prescribed_target

Topic: fair_division   Node: 81029ccf70b3

Provenance: helper lemma. OP-4721, IN-3774. Three-agent campaign step toward the joint question of arXiv:2612.44756 Section 5. After the directed test of 100569 and 100588–90, prescribe only the target. Compare 100594 and J-3463. Use EpistemicTriple.realize twice. The first allocation certifies forward for 0 and reverse for 1,2. The second certifies reverse for 0. Split on the safe comparison towards 0 to select the possible exception.

For three rows with the two specified partitions in the prescribed-target condition, realize the first as a complete allocation giving bundles Q,H,K to agents 0,1,2. It satisfies EEFX at one and REEFX and all ordinary comparisons with at most the exception of one nonzero agent towards agent 0.
-/

open EpistemicTriple

theorem joint_epistemic_of_prescribed_target {m : ℕ} (v : Fin 3 → Bag m → ℝ)
    (Q H K P C : Bag m) (d : Split Q H K) (q : Seat (v 0) Q H K)
    (h : Safe (v 1) H K) (k : Safe (v 2) K H)
    (one : Safe (v 1) H Q ∨ Safe (v 2) K Q)
    (f : is_alpha_eefx_bundle (v 1) 3 1 H) (g : is_alpha_eefx_bundle (v 2) 3 1 K)
    (s : Split Q P C) (p : Safe (v 1) P Q) (w : Safe (v 2) C Q) :
    ∃ σ : Fin m → Fin 3, is_alpha_eefx_allocation v 1 σ ∧ is_reefx_allocation v σ ∧
      bundle_of σ 0 = Q ∧ bundle_of σ 1 = H ∧ bundle_of σ 2 = K ∧
      ∃ r : Fin 3, r ≠ 0 ∧ ∀ i j : Fin 3, i ≠ j → (i ≠ r ∨ j ≠ 0) →
        ∀ g ∈ bundle_of σ j, v i ((bundle_of σ j).erase g) ≤ v i (bundle_of σ i) := by
  rcases realize d with ⟨σ, hσ0, hσ1, hσ2⟩
  use σ
  refine ⟨?_, ?_, hσ0, hσ1, hσ2, ?_⟩
  · intro i
    fin_cases i <;> dsimp
    · rw [hσ0]
      unfold is_alpha_eefx_bundle
      let Y : Fin 2 → Bag m := fun j => if j = 0 then H else K
      use Y
      refine ⟨?_, ?_, ?_⟩
      · intro p q_1 hpq
        fin_cases p <;> fin_cases q_1
        · contradiction
        · dsimp [Y]
          rw [Finset.disjoint_left]
          intro x hx kx
          exact (d x).2.2.2 hx kx
        · dsimp [Y]
          rw [Finset.disjoint_left]
          intro x hx kx
          exact (d x).2.2.2 kx hx
        · contradiction
      · ext x
        simp only [Finset.mem_biUnion, Finset.mem_univ, true_and, Finset.mem_sdiff]
        constructor
        · rintro ⟨j, hj⟩
          fin_cases j
          · dsimp [Y] at hj; intro hx; exact (d x).2.1 hx hj
          · dsimp [Y] at hj; intro hx; exact (d x).2.2.1 hx hj
        · intro hxQ
          rcases (d x).1 with hQ | hH | hK
          · exact False.elim (hxQ hQ)
          · use 0; simp [Y, hH]
          · use 1; simp [Y, hK]
      · intro p x hx
        rw [one_mul]
        fin_cases p
        · dsimp [Y] at hx ⊢; exact q.1 x hx
        · dsimp [Y] at hx ⊢; exact q.2 x hx
    · rw [hσ1]; exact f
    · rw [hσ2]; exact g
  · intro r
    fin_cases r <;> dsimp
    · rcases realize s with ⟨τ, τ0, τ1, τ2⟩
      use τ
      refine ⟨by rw [τ0, hσ0], ?_⟩
      intro i hi
      fin_cases i <;> dsimp
      · contradiction
      · rw [hσ0, τ1]
        exact p
      · rw [hσ0, τ2]
        exact w
    · use σ
      refine ⟨rfl, ?_⟩
      intro i hi
      fin_cases i <;> dsimp
      · rw [hσ1, hσ0]
        exact q.1
      · contradiction
      · rw [hσ1, hσ2]
        exact k
    · use σ
      refine ⟨rfl, ?_⟩
      intro i hi
      fin_cases i <;> dsimp
      · rw [hσ2, hσ0]
        exact q.2
      · rw [hσ2, hσ1]
        exact h
      · contradiction
  · rcases one with h1Q | h2Q
    · use 2
      refine ⟨by decide, ?_⟩
      intro i j hij hcond
      fin_cases i <;> fin_cases j <;> dsimp at hij hcond ⊢
      · contradiction
      · rw [hσ1, hσ0]; exact q.1
      · rw [hσ2, hσ0]; exact q.2
      · rw [hσ0, hσ1]; exact h1Q
      · contradiction
      · rw [hσ2, hσ1]; exact h
      · cases hcond with
        | inl hne => contradiction
        | inr hne => contradiction
      · rw [hσ1, hσ2]; exact k
      · contradiction
    · use 1
      refine ⟨by decide, ?_⟩
      intro i j hij hcond
      fin_cases i <;> fin_cases j <;> dsimp at hij hcond ⊢
      · contradiction
      · rw [hσ1, hσ0]; exact q.1
      · rw [hσ2, hσ0]; exact q.2
      · cases hcond with
        | inl hne => contradiction
        | inr hne => contradiction
      · contradiction
      · rw [hσ2, hσ1]; exact h
      · rw [hσ0, hσ2]; exact h2Q
      · rw [hσ1, hσ2]; exact k
      · contradiction
