import AFTD.Prelude

/-!
# condorcet_oblivious_tree_tail

Topic: social_choice   Node: fe9bd17be8a7

Provenance: helper lemma. IN-2930, OP-4157. The independent sampling argument in https://arxiv.org/pdf/2506.22133 and https://arxiv.org/pdf/2606.14666 motivates this separate question on fixed recipes. See state/campaigns/condorcet_oblivious_sampling_ceiling/ordered.md for the conditional rank model and experiments 83483 and 83610. The claim concerns inequalities for rank distributions, without deterministic realization.

Let nonnegative real weights p be given on a finite space. Let H take values in [0,1] and let n functions X indexed by Fin n take values zero or one. If each X and H has weighted sum u, any two distinct X have product of weighted sum u² and each H times X has weighted sum at least a, then n a ≤ u+n(n−1)u²/2.
-/

open Finset
set_option maxHeartbeats 3200000

theorem condorcet_oblivious_tree_tail
    {Ω : Type} [Fintype Ω] (n : ℕ)
    (p : Ω → ℝ) (hp : ∀ o, 0 ≤ p o)
    (H : Ω → ℝ) (hH : ∀ o, 0 ≤ H o ∧ H o ≤ 1)
    (X : Fin n → Ω → ℝ) (hX : ∀ i o, X i o = 0 ∨ X i o = 1)
    (u a : ℝ)
    (mass : ∑ o, p o * H o = u)
    (leaf : ∀ i, ∑ o, p o * X i o = u)
    (ind : ∀ i j, i ≠ j → ∑ o, p o * (X i o * X j o) = u^2)
    (test : ∀ i, a ≤ ∑ o, p o * (H o * X i o)) :
    (n:ℝ)*a ≤ u + n*((n:ℝ)-1)*u^2/2 := by
  classical
  let N (o : Ω) := ∑ i, X i o
  have int (o : Ω) : ∃ m : ℕ, N o = m := by
    refine ⟨∑ i, if X i o = 0 then 0 else 1,?_⟩
    unfold N
    rw [Nat.cast_sum]
    apply sum_congr rfl
    intro i _
    rcases hX i o with e|e <;> simp [e]
  have step (o : Ω) : H o * N o ≤ H o + (N o*N o - N o)/2 := by
    obtain ⟨m,hm⟩ := int o
    rw [hm]
    rcases m with _|m
    · simp [(hH o).1]
    rcases m with _|m
    · simp
    · push_cast
      have h : 0 ≤ (m:ℝ) := by positivity
      nlinarith only [(hH o).2,h,mul_le_mul_of_nonneg_right (hH o).2 h,sq_nonneg (m:ℝ)]
  have sum1 : ∑ o, p o * N o = n*u := by
    simp only [N,mul_sum]
    rw [sum_comm]
    simp [leaf]
  have sum2 : ∑ o, p o * (N o*N o) = n*(u+((n:ℝ)-1)*u^2) := by
    have q (i j : Fin n) : ∑ o, p o * (X i o*X j o) =
        (if i=j then u-u^2 else 0) + u^2 := by
      by_cases e : i=j
      · subst j
        have sq (o) : X i o*X i o = X i o := by rcases hX i o with h|h <;> simp [h]
        simp [sq,leaf]
      · simp [e,ind i j e]
    have row (i) : ∑ o, p o * (X i o*N o) = u+((n:ℝ)-1)*u^2 := by
      simp only [N,mul_sum]
      rw [sum_comm]
      simp only [q,sum_add_distrib,sum_ite_eq,mem_univ,if_true,sum_const,
        card_univ,Fintype.card_fin,nsmul_eq_mul]
      ring
    simp only [show ∀ o, N o * N o = ∑ i, X i o*N o from fun o => sum_mul univ (fun i => X i o) (N o),
      mul_sum]
    rw [sum_comm]
    simp [row]
    ring
  have low : n*a ≤ ∑ o, p o*(H o*N o) := by
    simp only [N,mul_sum]
    rw [sum_comm]
    simpa using sum_le_sum (s:=univ) (fun i _ => test i)
  have up := sum_le_sum (s:=univ) fun o _ => mul_le_mul_of_nonneg_left (step o) (hp o)
  simp only [mul_add,← mul_div_assoc,mul_sub,sum_add_distrib,← sum_div,
    sum_sub_distrib,mass,sum1,sum2] at up
  linarith only [low,up]
