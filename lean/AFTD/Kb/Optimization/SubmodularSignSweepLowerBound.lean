import AFTD.Prelude
import AFTD.Kb.Optimization.SubmodularPrefixMarginal
import AFTD.Kb.Optimization.SubmodularSignSweep
import AFTD.Kb.Optimization.SubmodularPermPrefix
import AFTD.Kb.GameTheoryEconomics.IsSubmodular

/-!
# submodular_sign_sweep_lower_bound

Topic: submodular   Node: d417b3c4fe97

Provenance: helper lemma. arXiv:2612.43047 Lemma 3.4

For any function f : Finset (Fin n) → ℝ satisfying is_submodular f and any permutation π : Equiv.Perm (Fin n), f (submodular_sign_sweep f π) ≥ f ∅ + ∑ i : Fin n, max (submodular_prefix_marginal f π i) 0.
-/

/-- Lower bound on the output value of SignSweep. -/
theorem submodular_sign_sweep_lower_bound {n : ℕ} (f : Finset (Fin n) → ℝ) (hf : is_submodular f)
    (π : Equiv.Perm (Fin n)) :
    f (submodular_sign_sweep f π) ≥ f ∅ + ∑ i : Fin n, max (submodular_prefix_marginal f π i) 0 := by
  let g : Fin n → ℝ := submodular_prefix_marginal f π
  let S : Finset (Fin n) := submodular_sign_sweep f π
  have key : ∀ t : ℕ, t ≤ n →
      f (S ∩ submodular_perm_prefix π t) ≥
        f ∅ + ∑ i ∈ Finset.univ.filter (fun i : Fin n => i.val < t), max (g i) 0 := by
    intro t
    induction t with
    | zero =>
      intro ht
      have hP0 : submodular_perm_prefix π 0 = ∅ := by
        simp [submodular_perm_prefix]
      simp [hP0]
    | succ t ih =>
      intro ht
      have hlt : t < n := Nat.lt_of_succ_le ht
      let j : Fin n := ⟨t, hlt⟩
      let e : Fin n := π j
      have hPsucc : submodular_perm_prefix π (t + 1) = insert e (submodular_perm_prefix π t) := by
        dsimp [e, j]
        ext x
        simp only [submodular_perm_prefix, Finset.mem_map, Equiv.coe_toEmbedding, Finset.mem_filter,
          Finset.mem_univ, true_and, Finset.mem_insert]
        constructor
        · rintro ⟨i, hi, rfl⟩
          by_cases h : i.val < t
          · exact Or.inr ⟨i, h, rfl⟩
          · left
            have hi' : i.val ≤ t := Nat.lt_succ_iff.mp hi
            have hval : i.val = t := by omega
            have hieq : i = ⟨t, hlt⟩ := Fin.ext (by simpa using hval)
            rw [hieq]
        · rintro (h | ⟨i, hi, rfl⟩)
          · rw [h]
            refine ⟨⟨t, hlt⟩, ?_, rfl⟩
            simp
          · exact ⟨i, Nat.lt_succ_of_lt hi, rfl⟩
      have heNot : e ∉ submodular_perm_prefix π t := by
        intro hx
        simp only [submodular_perm_prefix, Finset.mem_map, Equiv.coe_toEmbedding, Finset.mem_filter,
          Finset.mem_univ, true_and] at hx
        obtain ⟨i, hi, hpi⟩ := hx
        have hij : i = j := π.injective (by simpa [e] using hpi)
        have : i.val = t := congrArg Fin.val hij
        omega
      have heS : e ∈ S ↔ 0 < g j := by
        simp only [S, submodular_sign_sweep, Finset.mem_map, Equiv.coe_toEmbedding, Finset.mem_filter,
          Finset.mem_univ, true_and]
        constructor
        · rintro ⟨i, hi, hpi⟩
          have hij : i = j := π.injective (by simpa [e] using hpi)
          simpa [g, hij] using hi
        · intro h
          exact ⟨j, h, by simp [e]⟩
      have hQsucc : S ∩ submodular_perm_prefix π (t + 1) =
          if 0 < g j then insert e (S ∩ submodular_perm_prefix π t)
          else S ∩ submodular_perm_prefix π t := by
        rw [hPsucc]
        by_cases hpos : 0 < g j
        · rw [if_pos hpos]
          exact Finset.inter_insert_of_mem (heS.mpr hpos)
        · rw [if_neg hpos]
          exact Finset.inter_insert_of_notMem (fun he => hpos (heS.mp he))
      have hA : Finset.univ.filter (fun i : Fin n => i.val < t + 1) =
          insert j (Finset.univ.filter (fun i : Fin n => i.val < t)) := by
        ext i
        simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert]
        constructor
        · intro hi
          by_cases h : i.val < t
          · exact Or.inr h
          · left
            have hi' : i.val ≤ t := Nat.lt_succ_iff.mp hi
            have hval : i.val = t := by omega
            exact Fin.ext (by simpa [j] using hval)
        · rintro (h | hi)
          · subst h
            simp [j]
          · omega
      have hjNotA : j ∉ Finset.univ.filter (fun i : Fin n => i.val < t) := by
        simp [j]
      have ih' := ih (Nat.le_of_succ_le ht)
      by_cases hpos : 0 < g j
      · have hgj : g j = f (insert e (submodular_perm_prefix π t)) - f (submodular_perm_prefix π t) := by
          simp [g, submodular_prefix_marginal, j, hPsucc]
        have hsub := hf (S ∩ submodular_perm_prefix π t) (submodular_perm_prefix π t) e
          Finset.inter_subset_right heNot
        have hgain : g j ≤ f (insert e (S ∩ submodular_perm_prefix π t)) -
            f (S ∩ submodular_perm_prefix π t) := by
          linarith
        rw [hQsucc, if_pos hpos, hA, Finset.sum_insert hjNotA, max_eq_left hpos.le]
        linarith
      · have hle : g j ≤ 0 := le_of_not_gt hpos
        rw [hQsucc, if_neg hpos, hA, Finset.sum_insert hjNotA, max_eq_right hle]
        simpa using ih'
  have hPn : submodular_perm_prefix π n = Finset.univ := by
    ext x
    simp only [submodular_perm_prefix, Finset.mem_map, Equiv.coe_toEmbedding, Finset.mem_filter,
      Finset.mem_univ, true_and]
    constructor
    · intro hx
      trivial
    · intro _
      exact ⟨π.symm x, (π.symm x).isLt, by simp⟩
  have hkey := key n (le_refl n)
  have hAn : Finset.univ.filter (fun i : Fin n => i.val < n) = Finset.univ := by
    ext i; simp
  rw [hPn, Finset.inter_univ, hAn] at hkey
  exact hkey
