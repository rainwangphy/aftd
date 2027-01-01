import AFTD.Prelude

/-!
# hypermetric_feasible_coupling

Topic: combinatorics   Node: 9dcd044b925e

Provenance: helper lemma. OP-4383, step toward the unit hypermetric bound in arXiv:2612.38194, Section 4.

For finite I,J with |I|=|J|+1 and J nonempty there are nonnegative real Gᵢₖⱼₗ whose (ik,jl,ij,kl) marginals are 1−δᵢₖ,1+δⱼₗ,1,1.
-/

open Finset in
theorem hypermetric_feasible_coupling {I J : Type*} [Fintype I] [Fintype J] [DecidableEq I]
    [DecidableEq J] [Nonempty J] (card : Fintype.card I = Fintype.card J + 1) :
    ∃ G : I → I → J → J → ℝ, (∀ i k j l, 0 ≤ G i k j l) ∧
    (∀ i k, (∑ j, ∑ l, G i k j l) = if i = k then 0 else 1) ∧
    (∀ j l, (∑ i, ∑ k, G i k j l) = if j = l then 2 else 1) ∧
    (∀ i j, (∑ k, ∑ l, G i k j l) = 1) ∧
    (∀ k l, (∑ i, ∑ j, G i k j l) = 1) := by
  let a := fun i k : I => if i = k then (0:ℝ) else 1
  let b := fun j l : J => if j = l then (2:ℝ) else 1
  let s := (Fintype.card J:ℝ)
  have hs : 0 < s := by unfold s; positivity
  have ha (i) : ∑ k, a i k = s := by
    have t (k) : a i k = 1 - (if i = k then 1 else 0) := by unfold a; split <;> norm_num
    simp_rw [t]
    simp [sum_sub_distrib,card,s]
  have hb (j) : ∑ l, b j l = s+1 := by
    have t (l) : b j l = 1 + (if j = l then 1 else 0) := by unfold b; split <;> norm_num
    simp_rw [t]
    simp [sum_add_distrib,s]
  let G := fun i k j l => a i k * b j l / (s*(s+1))
  have g (i k j l) : G i k j l = G k i l j := by
    simp only [G,a,b,eq_comm (a:=i),eq_comm (a:=j)]
  have gc (i j) : ∑ k, ∑ l, G i k j l = 1 := by
    simp only [G,← sum_div,← mul_sum,hb,← sum_mul,ha]
    exact div_self (by positivity)
  refine ⟨G,?_,?_,?_,gc,?_⟩
  · intro i k j l
    unfold G a b
    split_ifs <;> positivity
  · intro i k
    change _ = a i k
    simp only [G,← sum_div,← mul_sum,hb,sum_const,card_univ,nsmul_eq_mul]
    change a i k * (s * (s+1)) / _ = _
    field_simp
  · intro j l
    change _ = b j l
    simp only [G,← sum_div,← sum_mul,ha,sum_const,card_univ,nsmul_eq_mul,card,Nat.cast_add,Nat.cast_one]
    change (s+1) * s * b j l / _ = _
    field_simp
  · intro k l
    simp_rw [fun i j => g i k j l]
    exact gc k l
