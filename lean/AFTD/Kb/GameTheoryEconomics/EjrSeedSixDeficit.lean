import AFTD.Prelude

/-!
# ejr_seed_six_deficit

Topic: social_choice   Node: 91477619c64a

Provenance: helper lemma. IN-3549, OP-22, arXiv:2007.01795 §7.1 Question 2. Experiment 95015, testing the rounding of dual loads for ejr_prepaid_seed_alternative. This concerns the array calculation. It leaves the unrestricted alternative open.

Nine integral purchases distributed over eighteen labels leave total deficit at least 1302 from two hits on every six-subset.
-/

namespace EJRSeedSix
open Finset

lemma arithmetic (z u : ℕ) (hz : 9 ≤ z) (hu : 27 ≤ 2*z+u) :
    1302 ≤ Nat.choose z 6 * 2 + u * Nat.choose z 5 := by
  by_cases big : 12 ≤ z
  · have h := Nat.choose_le_choose 6 big
    rw [show Nat.choose 12 6 = 924 by decide] at h
    omega
  have small : z ≤ 11 := by omega
  interval_cases z
  · rw [show Nat.choose 9 6 = 84 by decide, show Nat.choose 9 5 = 126 by decide]
    omega
  · rw [show Nat.choose 10 6 = 210 by decide, show Nat.choose 10 5 = 252 by decide]
    omega
  · rw [show Nat.choose 11 6 = 462 by decide, show Nat.choose 11 5 = 462 by decide]
    omega

lemma counts (c : Fin 18 → ℕ) (hc : ∑ j, c j = 9) :
    let Z := univ.filter (fun j => c j = 0)
    let U := univ.filter (fun j => c j = 1)
    9 ≤ Z.card ∧ 27 ≤ 2*Z.card+U.card := by
  intro Z U
  have cz : (∑ j, if c j = 0 then (1 : ℕ) else 0) = Z.card := by
    simp only [sum_boole, Nat.cast_id, Z]
  have cu : (∑ j, if c j = 1 then (1 : ℕ) else 0) = U.card := by
    simp only [sum_boole, Nat.cast_id, U]
  have first (j : Fin 18) : 1 ≤ c j + (if c j = 0 then 1 else 0) := by
    split <;> omega
  have second (j : Fin 18) : 2 ≤ c j + 2*(if c j = 0 then 1 else 0) +
      (if c j = 1 then 1 else 0) := by
    split_ifs <;> omega
  have h₁ := sum_le_sum (s := univ) (fun j _ => first j)
  have h₂ := sum_le_sum (s := univ) (fun j _ => second j)
  simp only [sum_const, card_univ, Fintype.card_fin, smul_eq_mul,
    sum_add_distrib, ← mul_sum, hc, cz, cu] at h₁ h₂
  omega

lemma anchors (b : Fin 3 → ℕ) (hb : ∑ i, b i = 3) (x : ℕ) :
    3 * (2 - x) ≤ ∑ i, (3 - b i - x) := by
  have point (i : Fin 3) : 3 ≤ (3 - b i - x) + b i + x := by omega
  have all := sum_le_sum (s := univ) (fun i _ => point i)
  simp only [sum_add_distrib, sum_const, card_univ, Fintype.card_fin,
    smul_eq_mul, hb] at all
  omega

end EJRSeedSix

open Finset

theorem ejr_seed_six_deficit (c : Fin 18 → ℕ) (hc : ∑ j, c j = 9) :
    1302 ≤ ∑ J ∈ (univ : Finset (Fin 18)).powersetCard 6, (2 - ∑ j ∈ J, c j) := by
  let Z := univ.filter (fun j => c j = 0)
  let U := univ.filter (fun j => c j = 1)
  have hz : 9 ≤ Z.card ∧ 27 ≤ 2*Z.card+U.card := EJRSeedSix.counts c hc
  have emptySum {J : Finset (Fin 18)} (sub : J ⊆ Z) : (∑ j ∈ J, c j) = 0 :=
    sum_eq_zero (fun j hj => (mem_filter.mp (sub hj)).2)
  have outside {i : Fin 18} (hi : i ∈ U) {I : Finset (Fin 18)} (sub : I ⊆ Z) :
      i ∉ I := by
    intro h
    have one : c i = 1 := (mem_filter.mp hi).2
    have zero : c i = 0 := (mem_filter.mp (sub h)).2
    omega
  let A := Z.powersetCard 6
  let P := U ×ˢ Z.powersetCard 5
  let f : Fin 18 × Finset (Fin 18) → Finset (Fin 18) := fun p => insert p.1 p.2
  let B := P.image f
  have inj : Set.InjOn f (↑P) := by
    rintro ⟨i, I⟩ hi ⟨j, J⟩ hj eq
    obtain ⟨iu, ip⟩ := mem_product.mp hi
    obtain ⟨ju, jp⟩ := mem_product.mp hj
    have iz : I ⊆ Z := (mem_powersetCard.mp ip).1
    have jz : J ⊆ Z := (mem_powersetCard.mp jp).1
    change insert i I = insert j J at eq
    have mem : i ∈ insert j J := by rw [← eq]; exact mem_insert_self _ _
    have same : i = j := (mem_insert.mp mem).resolve_right (outside iu jz)
    subst j
    have h := congrArg (fun T : Finset (Fin 18) => T.erase i) eq
    change (insert i I).erase i = (insert i J).erase i at h
    rw [erase_insert (outside iu iz), erase_insert (outside iu jz)] at h
    exact congrArg (fun T => (i,T)) h
  have one (J : Finset (Fin 18)) (h : J ∈ B) : J.card = 6 ∧ (∑ j ∈ J, c j) = 1 := by
    obtain ⟨⟨i, I⟩, hp, rfl⟩ := mem_image.mp h
    obtain ⟨iu, ip⟩ := mem_product.mp hp
    obtain ⟨sub, size⟩ := mem_powersetCard.mp ip
    have ni : i ∉ I := outside iu sub
    have ci : c i = 1 := (mem_filter.mp iu).2
    change (insert i I).card = 6 ∧ (∑ j ∈ insert i I, c j) = 1
    rw [card_insert_of_notMem ni, size, sum_insert ni, ci, emptySum sub]
    decide
  have zero (J : Finset (Fin 18)) (h : J ∈ A) : (∑ j ∈ J, c j) = 0 :=
    emptySum (mem_powersetCard.mp h).1
  have sep : Disjoint A B := by
    refine disjoint_left.mpr fun J ha hb => ?_
    exact Nat.zero_ne_one ((zero J ha).symm.trans (one J hb).2)
  have sub : A ∪ B ⊆ (univ : Finset (Fin 18)).powersetCard 6 := by
    intro J hj
    refine mem_powersetCard.mpr ⟨subset_univ _, ?_⟩
    rcases mem_union.mp hj with ha | hb
    · exact (mem_powersetCard.mp ha).2
    · exact (one J hb).1
  let loss (J : Finset (Fin 18)) := 2 - ∑ j ∈ J, c j
  have sumA : (∑ J ∈ A, loss J) = Nat.choose Z.card 6 * 2 := by
    calc
      _ = ∑ _J ∈ A, (2 : ℕ) := sum_congr rfl (fun J h => by simp [loss, zero J h])
      _ = _ := by rw [sum_const, smul_eq_mul]; exact congrArg (· * 2) (card_powersetCard 6 Z)
  have sumB : (∑ J ∈ B, loss J) = U.card * Nat.choose Z.card 5 := by
    calc
      _ = ∑ _J ∈ B, (1 : ℕ) := sum_congr rfl (fun J h => by simp [loss, (one J h).2])
      _ = _ := by
        rw [sum_const, smul_eq_mul, mul_one]
        unfold B
        rw [card_image_of_injOn inj]
        unfold P
        rw [card_product, card_powersetCard]
  calc
    1302 ≤ Nat.choose Z.card 6 * 2 + U.card * Nat.choose Z.card 5 :=
      EJRSeedSix.arithmetic _ _ hz.1 hz.2
    _ = ∑ J ∈ A ∪ B, loss J := by rw [sum_union sep, sumA, sumB]
    _ ≤ ∑ J ∈ (univ : Finset (Fin 18)).powersetCard 6, loss J :=
      sum_le_sum_of_subset sub
