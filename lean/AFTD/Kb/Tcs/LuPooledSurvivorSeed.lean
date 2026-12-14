import AFTD.Prelude
import AFTD.Kb.Tcs.LuShiftInjective
import AFTD.Kb.Tcs.LuShiftNextDropIff
import AFTD.Kb.Tcs.LuEdgeCycleStateBounds
import AFTD.Kb.Tcs.LuPooledSurvivorCount
import AFTD.Kb.Tcs.CslibURMStateExt

/-!
# lu_pooled_survivor_seed

Topic: graphs   Node: b45f006830ca

Provenance: helper lemma. For OP-3475, arXiv:2612.15984, Conjecture 1. AFTD complementary factor shift, conditional losses and runs.

Over any finite field with 2 nonzero, the initial pooled survivor count is positive for all n≥3.
-/

theorem lu_pooled_survivor_seed {F : Type} [Field F] [Finite F] (h2 : (2:F) ≠ 0)
    {n : ℕ} (hn : 3 ≤ n) : 0 < lu_pooled_survivor_count F n 0 := by
  open Polynomial LUShift LUEdge in
  classical
  rw [lu_pooled_survivor_count, Nat.card_pos_iff]
  refine ⟨?_, ?_⟩
  · by_cases he : Even n
    · have hB : (X : F[X]).natDegree = 1 := natDegree_X
      have hP : (1 : F[X]).natDegree = 0 := natDegree_one
      have hK : (-1 : F) ≠ 0 := neg_ne_zero.mpr one_ne_zero
      have hState : State n (-1 : F) (X : F[X]) 1 := {
        monic := monic_X
        pos := by rw [hB]; exact zero_lt_one
        small := by rw [hB]; omega
        low := by rw [degree_one, degree_X]; exact WithBot.coe_lt_coe.mpr zero_lt_one
        symB := by
          dsimp [Sign]
          simp only [X_comp]
          have h_odd : Odd (n + 1) := Even.add_odd he odd_one
          rw [Odd.neg_one_pow h_odd]
          simp
        symP := by
          dsimp [Sign]
          simp only [one_comp]
          rw [Even.neg_one_pow he]
          simp
        divides := by
          dsimp [N]
          have : n ≠ 0 := by omega
          simp [this]
      }
      have hdeg : (shift n (-1 : F) (X, 1)).1.natDegree = n - 1 := by
        have := LUGap.complement_degree hState hK
        rw [hB, hP] at this
        omega
      have hShiftState := hState.shifted hK
      refine ⟨⟨(-1 : F), shift n (-1 : F) (X, 1)⟩, hK, hShiftState, hdeg, ?_⟩
      intro i hi
      interval_cases i
      exact hdeg
    · have ho : Odd n := Nat.not_even_iff_odd.mp he
      have hB : ((X : F[X]) ^ 2 - 1).natDegree = 2 := by
        change ((X : F[X]) ^ 2 - C 1).natDegree = 2
        exact natDegree_X_pow_sub_C
      have hP : (-X : F[X]).natDegree = 1 := by
        rw [natDegree_neg, natDegree_X]
      have hK : (-2 : F) ≠ 0 := neg_ne_zero.mpr h2
      have hState : State n (-2 : F) ((X : F[X]) ^ 2 - 1) (-X) := {
        monic := monic_X_pow_sub_C 1 (by omega)
        pos := by rw [hB]; omega
        small := by rw [hB]; omega
        low := by
          rw [degree_neg, degree_X]
          have : ((X : F[X]) ^ 2 - 1).degree = 2 := by
            change ((X : F[X]) ^ 2 - C 1).degree = 2
            exact degree_X_pow_sub_C (by omega) 1
          rw [this]
          exact WithBot.coe_lt_coe.mpr (by decide)
        symB := by
          dsimp [Sign]
          simp only [sub_comp, pow_comp, X_comp, one_comp, neg_sq]
          have h_even : Even (n + 1) := Odd.add_odd ho odd_one
          rw [Even.neg_one_pow h_even]
          simp
        symP := by
          dsimp [Sign]
          simp only [neg_comp, X_comp, neg_neg]
          rw [Odd.neg_one_pow ho]
          simp
        divides := by
          dsimp [N]
          obtain ⟨m, rfl⟩ := ho
          have h_id : (X : F[X]) ^ (2 * m + 1 + 1) = ((X : F[X]) ^ 2) ^ (m + 1) := by
            rw [show 2 * m + 1 + 1 = 2 * (m + 1) by omega, pow_mul]
          have h_dvd1 : (X : F[X]) ^ 2 - 1 ∣ ((X : F[X]) ^ 2) ^ (m + 1) - 1 :=
            sub_one_dvd_pow_sub_one ((X : F[X]) ^ 2) (m + 1)
          have h_dvd : (X : F[X]) ^ 2 - 1 ∣ ((X : F[X]) ^ (2 * m + 1 + 1) - 1) + ((X : F[X]) ^ 2 - 1) := by
            rw [h_id]
            exact dvd_add h_dvd1 dvd_rfl
          have h_eq : -X * (X ^ (2 * m + 1) - -X) - C (-2 : F) = - (((X : F[X]) ^ (2 * m + 1 + 1) - 1) + ((X : F[X]) ^ 2 - 1)) := by
            rw [map_neg, map_ofNat]
            ring
          rw [h_eq]
          exact dvd_neg.mpr h_dvd
      }
      have hdeg : (shift n (-2 : F) ((X : F[X]) ^ 2 - 1, -X)).1.natDegree = n - 1 := by
        have := LUGap.complement_degree hState hK
        rw [hB, hP] at this
        omega
      have hShiftState := hState.shifted hK
      refine ⟨⟨(-2 : F), shift n (-2 : F) ((X : F[X]) ^ 2 - 1, -X)⟩, hK, hShiftState, hdeg, ?_⟩
      intro i hi
      interval_cases i
      exact hdeg
  · have : Fintype F := Fintype.ofFinite F
    let S : Finset (F × F[X] × F[X]) :=
      (Finset.univ.erase 0).biUnion (fun K => ({K} : Finset F) ×ˢ states n K)
    have h_inj : Function.Injective (fun (x : { t : F × F[X] × F[X] //
        t.1 ≠ 0 ∧ State n t.1 t.2.1 t.2.2 ∧
        t.2.1.natDegree = n - 1 ∧
        ∀ i ≤ 0, ((shift n t.1)^[i] t.2).1.natDegree = n - 1 }) =>
        (⟨x.1, by
          rcases x with ⟨⟨K, B, P⟩, hK, hState, -⟩
          simp only [S, Finset.mem_biUnion, Finset.mem_product, Finset.mem_erase,
            Finset.mem_univ, and_true, Finset.mem_singleton]
          exact ⟨K, hK, rfl, (mem_states h2).mpr hState⟩⟩ : { y // y ∈ S })) := by
      intro a b hab
      apply Subtype.ext
      exact Subtype.mk.inj hab
    exact Finite.of_injective _ h_inj
