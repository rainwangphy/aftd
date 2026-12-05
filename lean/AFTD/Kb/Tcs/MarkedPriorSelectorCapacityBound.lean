import AFTD.Prelude

/-!
# marked_prior_selector_capacity_bound

Topic: online_algorithms   Node: b473ae25bce2

Provenance: helper lemma. OP-3053, proposed here following arXiv:2612.01408 and arXiv:2406.15876. The general large-capacity limit with unknown t-wise activation law is not stated in those papers.

Every randomized capacity-k selector has some item whose weighted selection score is at most the average capacity bound. Applied to a family of conditional priors, this controls a distinguished item for arbitrary selectors.
-/

open Finset

theorem marked_prior_selector_capacity_bound {V : Type*} [Fintype V] [Nonempty V] [DecidableEq V]
    (k : ℕ) (w : Finset V → ℝ) (hw : ∀ R, 0≤ w R)
    (σ : Finset V → Finset V → ℝ) (hp : ∀ R S, 0≤ σ R S)
    (hn : ∀ R, (∑ S, σ R S)=1)
    (hf : ∀ R S, ¬(S⊆R ∧ S.card≤ k) → σ R S=0) :
    ∃ i : V, (Fintype.card V:ℝ)*(∑ R : Finset V, w R*(∑ S ∈ univ.filter (fun S : Finset V => i∈S),σ R S)) ≤
      ∑ R : Finset V, w R*(min k R.card:ℕ) := by
  classical
  let f := fun (R : Finset V) (i : V) => ∑ S ∈ univ.filter (fun S : Finset V => i∈S),σ R S
  have row (R : Finset V) : (∑ i : V,f R i)≤ (min k R.card:ℕ) := by
    have count (S : Finset V) : (∑ i : V,if i∈S then σ R S else 0)=(S.card:ℝ)*σ R S := by
      rw [← sum_filter]
      simp
    have bound (S : Finset V) : (S.card:ℝ)*σ R S≤ (min k R.card:ℕ)*σ R S := by
      by_cases h : S⊆R ∧ S.card≤ k
      · exact mul_le_mul_of_nonneg_right (by exact_mod_cast le_min h.2 (card_le_card h.1)) (hp R S)
      · rw [hf R S h,mul_zero,mul_zero]
    simp only [f,sum_filter]
    rw [sum_comm]
    simp only [count]
    have h := sum_le_sum (s:=univ) (fun S _ => bound S)
    rwa [← mul_sum,hn,mul_one] at h
  let a := fun i : V => ∑ R : Finset V, w R*f R i
  let B := ∑ R : Finset V, w R*(min k R.card:ℕ)
  have hsum : (∑ i : V,a i)≤ B := by
    dsimp only [a,B]
    rw [sum_comm]
    simp only [← mul_sum]
    exact sum_le_sum fun R _ => mul_le_mul_of_nonneg_left (row R) (hw R)
  by_contra! bad
  have hbad (i : V) : B<(Fintype.card V:ℝ)*a i := bad i
  have lt := sum_lt_sum_of_nonempty (s:=(univ : Finset V)) univ_nonempty (fun i _ => hbad i)
  simp only [sum_const,card_univ,nsmul_eq_mul,← mul_sum] at lt
  have pos : (0:ℝ)<Fintype.card V := by exact_mod_cast (Fintype.card_pos : 0<Fintype.card V)
  exact (not_lt_of_ge hsum) (lt_of_mul_lt_mul_left lt pos.le)
