import AFTD.Prelude
import AFTD.Kb.GameTheoryEconomics.LinearOrderToTotalPreorder
import AFTD.Kb.GameTheoryEconomics.TotalPreorder

/-!
# ejr_density_forced_prefix

Topic: social_choice   Node: 6c2b6f7c1ec9

Provenance: helper lemma. Step towards ejr_committee_monotone_chain_exists, OP-22, arXiv:2007.01795 open questions Q2. Maximum density route from memory 4342.

Suppose a profile has the three base and nonbase support bounds in ejr_density_trap_profile. At each of the first six steps of a ranking suppose the next candidate has, for some positive integer l, at least l times as many supporters with fewer than l winners as any candidate has unrepresented supporters. Then the first six winners are the six base candidates.
-/

open Finset in

theorem ejr_density_forced_prefix (A : Fin 54 → Finset (Fin 14)) (σ : Equiv.Perm (Fin 14))
    (base : ∀ (W : Finset (Fin 14)) (c : Fin 14), c.val < 6 → c ∉ W →
      (∀ x ∈ W, x.val < 6) →
      (Finset.univ.filter (fun i => c ∈ A i ∧ (A i ∩ W).card < 1)).card =
        if c.val < 2 then 13 else 7)
    (total : ∀ c : Fin 14, 6 ≤ c.val →
      (Finset.univ.filter (fun i => c ∈ A i)).card = 12)
    (rest : ∀ (W : Finset (Fin 14)) (c : Fin 14), 6 ≤ c.val →
      (∀ x : Fin 14, x.val < 2 → x ∈ W) →
      (Finset.univ.filter (fun i => c ∈ A i ∧ (A i ∩ W).card < 1)).card ≤ 6)
    (greedy : ∀ k < 6, let W := Finset.univ.filter fun c => (σ c).val < k;
      ∃ c : Fin 14, (σ c).val = k ∧ ∃ l : ℕ, 1 ≤ l ∧ ∀ b : Fin 14,
        (Finset.univ.filter (fun i => b ∈ A i ∧ (A i ∩ W).card < 1)).card * l ≤
        (Finset.univ.filter (fun i => c ∈ A i ∧ (A i ∩ W).card < l)).card) :
    ∀ x : Fin 14, x.val < 6 → (σ x).val < 6 := by
  let P (k : ℕ) := univ.filter fun x : Fin 14 => (σ x).val < k
  let B := univ.filter fun x : Fin 14 => x.val < 6
  have sizeB : B.card = 6 := by unfold B; decide
  have sizeP (k : ℕ) (hk : k ≤ 6) : (P k).card = k := by
    let z : Fin 14 := ⟨k, by omega⟩
    calc
      _ = (Finset.Iio z).card := by
        refine card_bij (fun x _ => σ x) ?_ ?_ ?_
        · intro x hx
          exact mem_Iio.mpr (Fin.lt_def.mpr (mem_filter.mp hx).2)
        · intro x _ y _ hxy
          exact σ.injective hxy
        · intro y hy
          have h : y.val < k := Fin.lt_def.mp (mem_Iio.mp hy)
          exact ⟨σ.symm y, mem_filter.mpr ⟨mem_univ _, by simpa using h⟩, σ.apply_symm_apply y⟩
      _ = k := Fin.card_Iio z
  have sub (k : ℕ) (hk : k ≤ 6) : P k ⊆ B := by
    induction k with
    | zero =>
      intro x hx
      exact False.elim (Nat.not_lt_zero _ (mem_filter.mp hx).2)
    | succ k ih =>
      have hlt : k < 6 := hk
      have old : ∀ x ∈ P k, x.val < 6 :=
        fun x hx => (mem_filter.mp (ih hlt.le hx)).2
      obtain ⟨c, hc, l, hl, best⟩ := greedy k hlt
      have cmp (b : Fin 14) :
          (univ.filter (fun i => b ∈ A i ∧ (A i ∩ P k).card < 1)).card * l ≤
          (univ.filter (fun i => c ∈ A i ∧ (A i ∩ P k).card < l)).card := best b
      have step : c.val < 6 := by
        by_contra! hc6
        have cap : (univ.filter (fun i => c ∈ A i ∧ (A i ∩ P k).card < l)).card ≤ 12 := by
          rw [← total c hc6]
          apply card_le_card
          intro i hi
          exact mem_filter.mpr ⟨mem_univ _, (mem_filter.mp hi).2.1⟩
        by_cases allHigh : ∀ x : Fin 14, x.val < 2 → x ∈ P k
        · obtain ⟨b, hb, hnb⟩ := exists_mem_notMem_of_card_lt_card
            (show (P k).card < B.card by rw [sizeP k hlt.le, sizeB]; exact hlt)
          have hcmp := cmp b
          rw [base _ b (mem_filter.mp hb).2 hnb old,
            if_neg (fun h => hnb (allHigh b h))] at hcmp
          have hl1 : l = 1 := by omega
          subst l
          have := rest _ c hc6 allHigh
          omega
        · push Not at allHigh
          obtain ⟨b, hb, hnb⟩ := allHigh
          have hcmp := cmp b
          rw [base _ b (by omega) hnb old, if_pos hb] at hcmp
          omega
      intro x hx
      have hxlt : (σ x).val < k+1 := (mem_filter.mp hx).2
      by_cases hxk : (σ x).val < k
      · exact ih hlt.le (mem_filter.mpr ⟨mem_univ _, hxk⟩)
      have hxc : x = c := σ.injective (Fin.ext (by omega))
      exact mem_filter.mpr ⟨mem_univ _, hxc.symm ▸ step⟩
  have heq : P 6 = B := eq_of_subset_of_card_le (sub 6 le_rfl)
    (by rw [sizeB, sizeP 6 le_rfl])
  intro x hx
  have hxP : x ∈ P 6 := heq.symm ▸ (show x ∈ B from mem_filter.mpr ⟨mem_univ _, hx⟩)
  exact (mem_filter.mp hxP).2
