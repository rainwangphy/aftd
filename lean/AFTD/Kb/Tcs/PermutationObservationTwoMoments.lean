import AFTD.Prelude

/-!
# permutation_observation_two_moments

Topic: graphs   Node: c1f96af94470

Provenance: helper lemma. Auxiliary argument for fixed-core reconstruction, arXiv:2612.02091v1, Corollary 4.6 and Theorem G.4.

For a nonempty finite family of orders of a finite set of rows, each row independently emits one letter with a normalized real weight. Equality of the full product-test observation polynomials for two row arrays implies equality of all single means and all products of latent row means at two observation times, including the diagonal. The result holds for every real test on the finite alphabet.
-/

open Finset

def permutation_observation_polynomial {I Ω A : Type*} [Fintype I] [Fintype A]
    (D : Finset Ω) (o : Ω → Equiv.Perm I) (p : I → A → ℝ) (F : I → A → ℝ) : ℝ :=
  ∑ s ∈ D, ∏ i, ∑ j, F i j * p (o s i) j

open Finset in
theorem permutation_observation_two_moments {I Ω A : Type*} [Fintype I] [DecidableEq I]
    [Fintype A] (D : Finset Ω) (hne : D.Nonempty) (o : Ω → Equiv.Perm I)
    (p q : I → A → ℝ) (hp : ∀ i, ∑ j, p i j = 1) (hq : ∀ i, ∑ j, q i j = 1)
    (he : ∀ F, permutation_observation_polynomial D o p F =
      permutation_observation_polynomial D o q F) (f : A → ℝ) :
    let P := fun i => ∑ j, f j * p i j
    let Q := fun i => ∑ j, f j * q i j
    (∀ i, ∑ s ∈ D, P (o s i) = ∑ s ∈ D, Q (o s i)) ∧
      (∀ i j, ∑ s ∈ D, P (o s i) * P (o s j) = ∑ s ∈ D, Q (o s i) * Q (o s j)) := by
  classical
  let ev (a : I → A → ℝ) (i : I) := ∑ z, f z * a i z
  have one_slot (a : I → A → ℝ) (ha : ∀ i, ∑ j, a i j = 1) (i : I) :
      permutation_observation_polynomial D o a (fun k z => if k=i then f z else 1) =
        ∑ s ∈ D, ev a (o s i) := by
    unfold permutation_observation_polynomial
    apply sum_congr rfl
    intro s _
    rw [prod_eq_single i]
    · simp [ev]
    · intro k _ hki
      simp [hki,ha]
    · simp
  have two_slots (a : I → A → ℝ) (ha : ∀ i, ∑ j, a i j = 1) (i j : I) (hij : i ≠ j) :
      permutation_observation_polynomial D o a
        (fun k z => if k=i ∨ k=j then f z else 1) =
        ∑ s ∈ D, ev a (o s i) * ev a (o s j) := by
    unfold permutation_observation_polynomial
    apply sum_congr rfl
    intro s _
    have hv (k : I) : (∑ z, (if k=i ∨ k=j then f z else 1) * a (o s k) z) =
        (if k=i then ev a (o s i) else 1) * (if k=j then ev a (o s j) else 1) := by
      by_cases hki : k=i <;> by_cases hkj : k=j <;> simp_all [ev]
    simp_rw [hv]
    rw [prod_mul_distrib]
    simp
  have h1 (i : I) : ∑ s ∈ D, ev p (o s i) = ∑ s ∈ D, ev q (o s i) := by
    rw [← one_slot p hp,← one_slot q hq,he]
  have h2 (i j : I) (hij : i ≠ j) :
      ∑ s ∈ D, ev p (o s i) * ev p (o s j) = ∑ s ∈ D, ev q (o s i) * ev q (o s j) := by
    rw [← two_slots p hp i j hij,← two_slots q hq i j hij,he]
  have agg (a : I → A → ℝ) :
      (∑ i, ∑ s ∈ D, ev a (o s i)) = D.card * ∑ i, ev a i := by
    rw [sum_comm]
    simp_rw [Equiv.sum_comp (o _) (ev a)]
    simp
  have htot : ∑ i, ev p i = ∑ i, ev q i := by
    have h := sum_congr (s₁ := (univ : Finset I)) rfl (fun i _ => h1 i)
    rw [agg,agg] at h
    exact (mul_left_cancel₀ (by exact_mod_cast hne.card_pos.ne') h)
  have diag (a : I → A → ℝ) (i : I) :
      ∑ s ∈ D, ev a (o s i) * ev a (o s i) =
        (∑ j, ev a j) * (∑ s ∈ D, ev a (o s i)) -
        ∑ j ∈ univ.erase i, ∑ s ∈ D, ev a (o s i) * ev a (o s j) := by
    rw [mul_sum,sum_comm (s := univ.erase i) (t := D),←sum_sub_distrib]
    apply sum_congr rfl
    intro s _
    rw [← mul_sum]
    have h := sum_erase_add (s := univ) (fun j => ev a (o s j)) (mem_univ i)
    rw [Equiv.sum_comp (o s) (ev a)] at h
    rw [← h]
    ring
  refine ⟨h1,fun i j => ?_⟩
  by_cases hij : i=j
  · subst j
    change ∑ s ∈ D, ev p (o s i) * ev p (o s i) = _
    rw [diag p i]
    change _ = ∑ s ∈ D, ev q (o s i) * ev q (o s i)
    rw [diag q i,htot,h1 i]
    congr 1
    exact sum_congr rfl fun j hj => h2 i j (mem_erase.mp hj).1.symm
  · exact h2 i j hij
