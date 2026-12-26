import AFTD.Prelude

/-!
# subsidy_three_duplicate_of_failure

Topic: fair_division   Node: 02000469d1aa

Provenance: helper lemma. OP-4525, IN-2862. Cut grid proof for three monotone valuations.

Given a real three by three valuation matrix, suppose no permutation of the bundles permits envy-free payments in the unit interval. Some assignment using one bundle twice earns more than every permutation by strictly more than one.
-/

namespace SubsidyThreeDup

lemma third : ∀ i j : Fin 3, i ≠ j → ∃ k, i ≠ k ∧ j ≠ k := by decide

lemma cover : ∀ i j k : Fin 3, i ≠ j → i ≠ k → j ≠ k →
    ∀ l, l = i ∨ l = j ∨ l = k := by decide

lemma sum3 (i j k : Fin 3) (a : i ≠ j) (b : i ≠ k) (c : j ≠ k) (f : Fin 3 → ℝ) :
    (∑ l, f l) = f i + f j + f k := by
  have s : (Finset.univ : Finset (Fin 3)) = {i, j, k} := by
    ext l
    simpa using cover i j k a b c l
  rw [s, Finset.sum_insert (by simp [a, b]), Finset.sum_insert (by simp [c]),
    Finset.sum_singleton, add_assoc]

lemma paths (e : Fin 3 → Fin 3 → ℝ)
    (r : ∀ i, e i i = 0)
    (p : ∀ i j, i ≠ j → e i j + e j i ≤ 0 ∧ e i j ≤ 1)
    (q : ∀ i j k, i ≠ j → i ≠ k → j ≠ k →
      e i j + e j k + e k i ≤ 0 ∧ e i j + e j k ≤ 1) :
    ∃ t : Fin 3 → ℝ, (∀ i, 0 ≤ t i ∧ t i ≤ 1) ∧ ∀ i j, e i j + t j ≤ t i := by
  have exists_best (i : Fin 3) : ∃ s : Fin 3 × Fin 3,
      ∀ j k, e i j + e j k ≤ e i s.1 + e s.1 s.2 := by
    obtain ⟨s, -, hs⟩ := Finset.exists_max_image Finset.univ
      (fun z : Fin 3 × Fin 3 => e i z.1 + e z.1 z.2) Finset.univ_nonempty
    exact ⟨s, fun j k => hs (j, k) (Finset.mem_univ _)⟩
  choose s hs using exists_best
  let t := fun i => e i (s i).1 + e (s i).1 (s i).2
  have ht (i j k) : e i j + e j k ≤ t i := hs i j k
  have one (i j) : e i j ≤ t i := by simpa [r] using ht i j j
  have nn (i) : 0 ≤ t i := by simpa [r] using one i i
  have small (i j) : e i j ≤ 1 := by
    by_cases a : i = j
    · simp [a, r]
    exact (p i j a).2
  have bound (i j k) : e i j + e j k ≤ 1 := by
    by_cases a : i = j
    · simpa [a, r] using small j k
    by_cases b : i = k
    · subst k
      exact (p i j a).1.trans zero_le_one
    by_cases c : j = k
    · simpa [← c, r] using small i j
    exact (q i j k a b c).2
  have trim (i j k l) : e i j + (e j k + e k l) ≤ t i := by
    by_cases a : i = j
    · simpa [a, r] using ht j k l
    by_cases b : i = k
    · subst k
      linarith only [(p i j a).1, one i l]
    by_cases c : j = k
    · simpa [← c, r] using ht i j l
    rcases cover i j k a b c l with h|h|h <;> subst l
    · rw [← add_assoc]
      exact (q i j k a b c).1.trans (nn i)
    · exact (add_le_add_right (p j k c).1 (e i j)).trans (by simpa using one i j)
    · simpa [r] using ht i j k
  exact ⟨t, fun i => ⟨nn i, bound i (s i).1 (s i).2⟩,
    fun i j => trim i j (s j).1 (s j).2⟩

end SubsidyThreeDup

theorem subsidy_three_duplicate_of_failure
    (w : Fin 3 → Fin 3 → ℝ)
    (hf : ¬ ∃ (π : Equiv.Perm (Fin 3)) (p : Fin 3 → ℝ),
      (∀ i, 0 ≤ p i ∧ p i ≤ 1) ∧ ∀ i j, w i (π j) + p j ≤ w i (π i) + p i) :
    ∃ (k : Fin 3) (d : Fin 3 → Fin 3),
      (Finset.univ.filter fun i => d i = k).card = 2 ∧
      ∀ π : Equiv.Perm (Fin 3), (∑ i, w i (π i)) + 1 < ∑ i, w i (d i) := by
  classical
  obtain ⟨π, -, hπ⟩ := Finset.exists_max_image Finset.univ
    (fun σ : Equiv.Perm (Fin 3) => ∑ i, w i (σ i)) Finset.univ_nonempty
  have mx (σ : Equiv.Perm (Fin 3)) : (∑ i, w i (σ i)) ≤ ∑ i, w i (π i) :=
    hπ σ (Finset.mem_univ _)
  by_contra hn
  have db (d : Fin 3 → Fin 3) (k : Fin 3)
      (hk : (Finset.univ.filter fun i => d i = k).card = 2) :
      (∑ i, w i (d i)) ≤ (∑ i, w i (π i)) + 1 := by
    by_contra! h
    exact hn ⟨k, d, hk, fun σ => lt_of_le_of_lt (add_le_add_left (mx σ) 1) h⟩
  let e := fun i j => w i (π j) - w i (π i)
  have pair (i j : Fin 3) (a : i ≠ j) : e i j + e j i ≤ 0 ∧ e i j ≤ 1 := by
    obtain ⟨k, b, c⟩ := SubsidyThreeDup.third i j a
    have s := SubsidyThreeDup.sum3 i j k a b c
    constructor
    · have h := mx ((Equiv.swap i j).trans π)
      rw [s, s] at h
      simp only [Equiv.trans_apply, Equiv.swap_apply_left, Equiv.swap_apply_right,
        Equiv.swap_apply_of_ne_of_ne b.symm c.symm] at h
      unfold e
      linarith only [h]
    · let d := fun l => if l = i then π j else π l
      have hx : (Finset.univ.filter fun l => d l = π j) = {i, j} := by
        ext l
        by_cases h : l = i <;> simp [d, h]
      have h := db d (π j) (by rw [hx]; simp [a])
      rw [s, s] at h
      simp only [d, if_pos rfl, if_neg a.symm, if_neg b.symm] at h
      unfold e
      linarith only [h]
  have triple (i j k : Fin 3) (a : i ≠ j) (b : i ≠ k) (c : j ≠ k) :
      e i j + e j k + e k i ≤ 0 ∧ e i j + e j k ≤ 1 := by
    have s := SubsidyThreeDup.sum3 i j k a b c
    constructor
    · have h := mx (((Equiv.swap j k).trans (Equiv.swap i j)).trans π)
      rw [s, s] at h
      simp only [Equiv.trans_apply, Equiv.swap_apply_left, Equiv.swap_apply_right,
        Equiv.swap_apply_of_ne_of_ne a b, Equiv.swap_apply_of_ne_of_ne b.symm c.symm] at h
      unfold e
      linarith only [h]
    · let d := fun l => if l = i then π j else if l = j then π k else π l
      have hx : (Finset.univ.filter fun l => d l = π k) = {j, k} := by
        ext l
        by_cases h : l = i
        · simp [h, d, a, b, c]
        by_cases h' : l = j <;> simp [d, h, h', a.symm]
      have h := db d (π k) (by rw [hx]; simp [c])
      rw [s, s] at h
      simp only [d, if_pos rfl, if_neg a.symm, if_neg b.symm, if_neg c.symm, if_true] at h
      unfold e
      linarith only [h]
  obtain ⟨t, ht, hc⟩ := SubsidyThreeDup.paths e (by intro i; exact sub_self _) pair triple
  apply hf
  refine ⟨π, t, ht, fun i j => ?_⟩
  have h : w i (π j) - w i (π i) + t j ≤ t i := hc i j
  linarith only [h]
