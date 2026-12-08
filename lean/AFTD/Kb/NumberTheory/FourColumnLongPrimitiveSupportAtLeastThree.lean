import AFTD.Prelude
import AFTD.Kb.NumberTheory.IntBoxTwo
import AFTD.Kb.NumberTheory.PrimitiveTwoBoxVectorsLength

/-!
# four_column_long_primitive_support_at_least_three

Topic: elementary_number_theory   Node: 9ba9979855eb

Provenance: helper lemma. arXiv:2610.16562, Conjecture 1 (four-column boundary reduction)

A primitive nonnegative four-column square kernel relation longer than 2m has at least three positive coefficients.
-/

open Finset

theorem four_column_three_support_positive_except_zero
    (u : Fin 4 → ℤ) (hu : ∀ i, 0 ≤ u i)
    (hcard : 3 ≤ (Finset.univ.filter fun i : Fin 4 => 0<u i).card)
    (k : Fin 4) (hk : u k=0) :
    ∀ i, i≠k → 0<u i := by
  classical
  let S : Finset (Fin 4) := Finset.univ.filter fun i => 0<u i
  have hmem (i : Fin 4) : i∈S ↔ 0<u i := by simp [S]
  change 3 ≤ S.card at hcard
  intro i hik
  by_contra! hn
  have hi : u i=0 := by have := hu i; omega
  have hsub : S ⊆ (Finset.univ.erase k).erase i := by
    intro j hj
    have hp : 0<u j := (hmem j).mp hj
    simp only [mem_erase,mem_univ,and_true]
    constructor
    · intro he
      subst j
      omega
    · intro he
      subst j
      omega
  have hle : S.card ≤ ((Finset.univ.erase k).erase i).card := Finset.card_le_card hsub
  have htwo : ((Finset.univ.erase k).erase i : Finset (Fin 4)).card=2 := by simp [hik]
  omega

theorem four_column_long_primitive_support_at_least_three
    (m : ℕ) (hm : 1 ≤ m) (a b u : Fin 4 → ℤ)
    (hbox : ∀ i, (a i,b i) ∈ int_box_two m)
    (hinj : Function.Injective (fun i : Fin 4 => (a i,b i)))
    (hu : ∀ i, 0 ≤ u i)
    (hua : (∑ i, u i*a i)=0) (hub : (∑ i, u i*b i)=0)
    (hprim : ∀ n : ℕ, (∀ i, (n:ℤ) ∣ u i) → n ∣ 1)
    (hlarge : 2*(m:ℤ) < ∑ i, u i) :
    3 ≤ (Finset.univ.filter fun i : Fin 4 => 0 < u i).card := by
  classical
  let S : Finset (Fin 4) := Finset.univ.filter fun i => 0 < u i
  have hmem (i : Fin 4) : i ∈ S ↔ 0 < u i := by simp [S]
  change 3 ≤ S.card
  by_contra! hsmall
  have hsum (f : Fin 4 → ℤ) : (∑ i, u i * f i) = ∑ i ∈ S, u i*f i := by
    symm
    apply Finset.sum_subset (Finset.filter_subset _ _)
    intro j hj hnot
    have hz : u j = 0 := by
      have hn : ¬0<u j := by simpa [hmem] using hnot
      have := hu j
      omega
    simp [hz]
  by_cases hcard : S.card ≤ 1
  · obtain ⟨i,hi⟩ := Finset.card_le_one_iff_subset_singleton.mp hcard
    have hzero (j : Fin 4) (hji : j ≠ i) : u j=0 := by
      have hn : j ∉ S := by
        intro hj
        have := hi hj
        simp only [Finset.mem_singleton] at this
        exact hji this
      have hn' : ¬0<u j := by simpa [hmem] using hn
      have := hu j
      omega
    have hs : (∑ j, u j)=u i := by
      calc
        _ = ∑ j ∈ S, u j*1 := by simpa using hsum (fun _ => 1)
        _ = u i := by
          by_cases his : i∈S
          · have hs' : S={i} := by
              apply Finset.Subset.antisymm hi
              intro j hj
              simp only [Finset.mem_singleton] at hj
              simpa [hj] using his
            simp [hs']
          · have hs' : S=∅ := by
              apply Finset.eq_empty_iff_forall_notMem.mpr
              intro j hj
              have hji := hi hj
              simp only [Finset.mem_singleton] at hji
              exact his (hji ▸ hj)
            simp [hs']
            have hi0 : u i=0 := by
              have : ¬0<u i := by simpa [hmem] using his
              have := hu i
              omega
            exact hi0.symm
    have hmz : (1:ℤ) ≤ m := by exact_mod_cast hm
    have hpos : 0<u i := by omega
    have hd : ∀ j, ((u i).natAbs:ℤ) ∣ u j := by
      intro j
      by_cases hji : j=i
      · subst j
        rw [Int.natCast_natAbs,abs_of_pos hpos]
      · rw [hzero j hji]
        exact dvd_zero _
    have h1 : (u i).natAbs=1 := Nat.dvd_one.mp (hprim (u i).natAbs hd)
    have h1z : u i=1 := by
      have hh : ((u i).natAbs:ℤ)=1 := by exact_mod_cast h1
      rw [Int.natCast_natAbs,abs_of_pos hpos] at hh
      exact hh
    omega
  · have htwo : S.card=2 := by omega
    obtain ⟨i,j,hij,hS⟩ := Finset.card_eq_two.mp htwo
    have hi : 0<u i := (hmem i).mp (by rw [hS]; simp)
    have hj : 0<u j := (hmem j).mp (by rw [hS]; simp [hij])
    have hzero (k : Fin 4) (hki : k≠i) (hkj : k≠j) : u k=0 := by
      have hn : k∉S := by rw [hS]; simp [hki,hkj]
      have hn' : ¬0<u k := by simpa [hmem] using hn
      have := hu k
      omega
    have hsu : (∑ k,u k)=u i+u j := by
      simpa [hS,hij] using hsum (fun _ => 1)
    have hsa : u i*a i+u j*a j=0 := by simpa [hS,hij] using (hsum a).symm.trans hua
    have hsb : u i*b i+u j*b j=0 := by simpa [hS,hij] using (hsum b).symm.trans hub
    have hp : ∀ n : ℕ, (n:ℤ) ∣ u i → (n:ℤ) ∣ u j → n ∣ 1 := by
      intro n hn1 hn2
      apply hprim n
      intro k
      by_cases hki : k=i
      · simpa [hki] using hn1
      · by_cases hkj : k=j
        · simpa [hkj] using hn2
        · rw [hzero k hki hkj]
          exact dvd_zero _
    have hh := primitive_two_box_vectors_length m (a i,b i) (a j,b j) (hinj.ne hij)
      (hbox i) (hbox j) (u i) (u j) hi hj hsa hsb hp
    omega
