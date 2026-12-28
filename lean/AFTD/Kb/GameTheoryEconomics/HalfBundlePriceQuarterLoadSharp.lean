import AFTD.Prelude
import AFTD.Kb.GameTheoryEconomics.HalfBundlePriceQuarterPairRounding

/-!
# half_bundle_price_quarter_load_sharp

Topic: fair_division   Node: 12ef7e4ef009

Provenance: original. Related work: OP-4146. Sharpness of the support-preserving column capacity in half_bundle_price_quarter_pair_rounding. The star in lower.md gives the instance with four branches. The paper arXiv:2612.31277 concerns subadditive shares.

There is a nonnegative integer transport on nine rows indexed by Option (Fin 4 × Fin 2) and twelve columns indexed by Fin 4 × Option (Fin 2), with row sums four, column sums three and acyclic support in the sense that any nonempty set of positive entries has an entry unique in its row or column within the set. Every nonnegative real matrix supported on these entries with row sums one and at most two positive entries per row has a column of sum at least 5/6. Moreover, 5/6 is the least real c such that for every nonnegative integer matrix x on arbitrary finite row and column sets with row sums four, column sums three and acyclic support as above, there are six nonnegative real matrices supported on x, each with row sums one, exactly two positive entries per row and column sums at most c, whose entrywise average equals x/4.
-/

open Finset

set_option maxHeartbeats 1000000 in
private theorem half_bundle_sharp_star :
    ∃ x : Option (Fin 4 × Fin 2) → Fin 4 × Option (Fin 2) → ℕ,
      (∀ i, ∑ j, x i j = 4) ∧
      (∀ j, ∑ i, x i j = 3) ∧
      (∀ E : Finset (Option (Fin 4 × Fin 2) × (Fin 4 × Option (Fin 2))),
        E.Nonempty → (∀ e ∈ E, 0 < x e.1 e.2) →
        ∃ e ∈ E, (∀ z ∈ E, z.1 = e.1 → z = e) ∨ (∀ z ∈ E, z.2 = e.2 → z = e)) ∧
      ∀ y : Option (Fin 4 × Fin 2) → Fin 4 × Option (Fin 2) → ℝ,
        (∀ i j, 0 ≤ y i j) → (∀ i j, x i j = 0 → y i j = 0) →
        (∀ i, ∑ j, y i j = 1) →
        (∀ i, (univ.filter fun j => 0 < y i j).card ≤ 2) →
        ∃ j, 5/6 ≤ ∑ i, y i j := by
  let x : Option (Fin 4 × Fin 2) → Fin 4 × Option (Fin 2) → ℕ := fun i j =>
    match i with
    | none => if j.2 = none then 1 else 0
    | some p => if j = (p.1, none) then 1 else if j = (p.1, some p.2) then 3 else 0
  refine ⟨x, ?_, ?_, ?_, ?_⟩
  · unfold x
    decide
  · unfold x
    decide
  · intro E hE hp
    by_cases priv : ∃ b t i, (i, b, some t) ∈ E
    · obtain ⟨b,t,i,hi⟩ := priv
      have only (a) (ha : (a,b,some t) ∈ E) : a = some (b,t) := by
        have h := hp _ ha
        cases a with
        | none => simp [x] at h
        | some p =>
          rcases p with ⟨d,k⟩
          by_cases hb : b = d
          · subst d
            by_cases ht : t = k
            · rw [ht]
            simp [x,ht] at h
          simp [x,hb] at h
      refine ⟨_,hi,Or.inr ?_⟩
      rintro ⟨a,j⟩ ha he
      change j = (b,some t) at he
      subst j
      exact Prod.ext ((only a ha).trans (only i hi).symm) rfl
    have shared (i b t) (h : (i,b,t) ∈ E) : t = none := by
      cases t with
      | none => rfl
      | some k => exact (priv ⟨b,k,i,h⟩).elim
    by_cases branch : ∃ p j, (some p,j) ∈ E
    · obtain ⟨p,j,hj⟩ := branch
      have only (g) (hg : (some p,g) ∈ E) : g = (p.1,none) := by
        rcases g with ⟨b,t⟩
        obtain rfl := shared _ _ _ hg
        have h := hp _ hg
        by_cases he : b = p.1
        · rw [he]
        simp [x,he] at h
      refine ⟨_,hj,Or.inl ?_⟩
      rintro ⟨a,g⟩ hg he
      change a = some p at he
      subst a
      exact Prod.ext rfl ((only g hg).trans (only j hj).symm)
    have only (a g) (h : (a,g) ∈ E) : a = none := by
      cases a with
      | none => rfl
      | some p => exact (branch ⟨p,g,h⟩).elim
    obtain ⟨⟨i,j⟩,hij⟩ := hE
    refine ⟨_,hij,Or.inr ?_⟩
    rintro ⟨a,g⟩ hg he
    exact Prod.ext ((only a g hg).trans (only i j hij).symm) he
  intro y hy hs hr hc
  let S := univ.filter fun j => 0 < y none j
  have total : ∑ j ∈ S, y none j = 1 := by
    rw [← hr none]
    refine sum_subset (subset_univ _) ?_
    intro j hj hj'
    exact le_antisymm (le_of_not_gt fun h => hj' (mem_filter.mpr ⟨hj,h⟩)) (hy _ _)
  have nonempty : S.Nonempty := by
    by_contra h
    rw [not_nonempty_iff_eq_empty.mp h, sum_empty] at total
    norm_num at total
  have heavy : (∑ _j ∈ S, (1/2:ℝ)) ≤ ∑ j ∈ S, y none j := by
    have hcard : (S.card : ℝ) ≤ 2 := by exact_mod_cast (show S.card ≤ 2 from hc none)
    rw [total, sum_const, nsmul_eq_mul]
    linarith
  obtain ⟨⟨b,t⟩,_,hbig⟩ := exists_le_of_sum_le nonempty heavy
  have ht : t = none := by
    by_contra ht'
    have hzero := hs none (b,t) (by simp [x,ht'])
    linarith
  subst t
  by_contra! bad
  have lower (a : Fin 2) : 1/6 < y (some (b,a)) (b,none) := by
    have mass : ∑ j ∈ ({(b,none), (b,some a)} : Finset (Fin 4 × Option (Fin 2))),
        y (some (b,a)) j = 1 := by
      rw [← hr (some (b,a))]
      refine sum_subset (subset_univ _) ?_
      intro j _ hj
      simp only [mem_insert, mem_singleton, not_or] at hj
      exact hs _ _ (by simp [x,hj.1,hj.2])
    simp at mass
    have small := (single_le_sum (f := fun i => y i (b,some a))
      (fun i _ => hy i _) (mem_univ (some (b,a)))).trans_lt (bad _)
    linarith
  have upper := (sum_le_sum_of_subset_of_nonneg
    (f := fun i => y i (b,none)) (subset_univ {none, some (b,0), some (b,1)})
    (fun i _ _ => hy i _)).trans_lt (bad _)
  simp at upper
  linarith only [upper,hbig,lower 0,lower 1]

theorem half_bundle_price_quarter_load_sharp :
    (∃ x : Option (Fin 4 × Fin 2) → Fin 4 × Option (Fin 2) → ℕ,
      (∀ i, ∑ j, x i j = 4) ∧
      (∀ j, ∑ i, x i j = 3) ∧
      (∀ E : Finset (Option (Fin 4 × Fin 2) × (Fin 4 × Option (Fin 2))),
        E.Nonempty → (∀ e ∈ E, 0 < x e.1 e.2) →
        ∃ e ∈ E, (∀ z ∈ E, z.1 = e.1 → z = e) ∨ (∀ z ∈ E, z.2 = e.2 → z = e)) ∧
      ∀ y : Option (Fin 4 × Fin 2) → Fin 4 × Option (Fin 2) → ℝ,
        (∀ i j, 0 ≤ y i j) → (∀ i j, x i j = 0 → y i j = 0) →
        (∀ i, ∑ j, y i j = 1) →
        (∀ i, (univ.filter fun j => 0 < y i j).card ≤ 2) →
        ∃ j, 5/6 ≤ ∑ i, y i j) ∧
    IsLeast {c : ℝ | ∀ (I G : Type) [Fintype I] [Fintype G] [DecidableEq I] [DecidableEq G]
      (x : I → G → ℕ), (∀ i, ∑ j, x i j = 4) → (∀ j, ∑ i, x i j = 3) →
      (∀ E : Finset (I × G), E.Nonempty → (∀ e ∈ E, 0 < x e.1 e.2) →
        ∃ e ∈ E, (∀ z ∈ E, z.1 = e.1 → z = e) ∨ (∀ z ∈ E, z.2 = e.2 → z = e)) →
      ∃ y : Fin 6 → I → G → ℝ,
        (∀ t i j, 0 ≤ y t i j) ∧ (∀ t i j, x i j = 0 → y t i j = 0) ∧
        (∀ i j, (∑ t, y t i j) / 6 = (x i j : ℝ) / 4) ∧
        (∀ t i, ∑ j, y t i j = 1) ∧
        (∀ t i, (univ.filter fun j => 0 < y t i j).card = 2) ∧
        (∀ t j, ∑ i, y t i j ≤ c)} (5/6) := by
  refine ⟨half_bundle_sharp_star, ?_, ?_⟩
  · intro I G _ _ _ _ x hr hc peel
    obtain ⟨a,ha,rows,pairs,loads⟩ := half_bundle_price_quarter_pair_rounding x hr hc peel
    refine ⟨fun t i j => (a t i j : ℝ) / 6, ?_, ?_, ?_, ?_, ?_, ?_⟩
    · intro t i j
      positivity
    · intro t i j hz
      have h : ∑ s, a s i j = 0 := by rw [ha i j, hz, Nat.mul_zero]
      simp [sum_eq_zero_iff.mp h t (mem_univ _)]
    · intro i j
      rw [← sum_div, ← Nat.cast_sum, ha i j]
      push_cast
      ring
    · intro t i
      rw [← sum_div, ← Nat.cast_sum, rows t i]
      norm_num
    · intro t i
      simp only [div_pos_iff_of_pos_right (by norm_num : (0:ℝ) < 6), Nat.cast_pos]
      exact pairs t i
    · intro t j
      rw [← sum_div, ← Nat.cast_sum]
      exact div_le_div_of_nonneg_right (by exact_mod_cast loads t j) (by norm_num)
  · intro c hc
    obtain ⟨x,hr,hcol,peel,force⟩ := half_bundle_sharp_star
    obtain ⟨y,hy,hs,_,rows,pairs,loads⟩ := hc _ _ x hr hcol peel
    obtain ⟨j,hj⟩ := force (y 0) (hy 0) (hs 0) (rows 0) (fun i => (pairs 0 i).le)
    exact hj.trans (loads 0 j)
