import AFTD.Prelude

/-!
# three_wise_active_conditional_count_variance

Topic: online_algorithms   Node: 9680cc24b9d1

Provenance: helper lemma. OP-3053, proposed here following arXiv:2612.01408 and arXiv:2406.15876. The general large-capacity limit with unknown t-wise activation law is not stated in those papers.

Conditional on one positive-marginal item being active, the other active count has mean equal to the sum of the remaining marginals and variance at most that sum under three-wise independence.
-/

open Finset

private theorem finite_pair_moment_count_bound {Ω V : Type*} [Fintype Ω] [DecidableEq V]
    (J : Finset V) (w : Ω → ℝ) (I : Ω → V → ℝ) (x : V → ℝ)
    (h₀ : (∑ o,w o)=1) (h₁ : ∀ j∈J,(∑ o,w o*I o j)=x j)
    (h₂ : ∀ j∈J,∀ l∈J,(∑ o,w o*I o j*I o l)≤ x j*x l+(if l=j then x j else 0)) :
    let Y := fun o => ∑ j∈J,I o j
    let m := ∑ j∈J,x j
    (∑ o,w o*Y o)=m ∧ (∑ o,w o*(Y o-m)^2)≤ m := by
  classical
  let Y := fun o => ∑ j∈J,I o j
  let m := ∑ j∈J,x j
  have E : (∑ o,w o*Y o)=m := by
    simp only [Y,mul_sum]
    rw [sum_comm]
    exact sum_congr rfl h₁
  have term (o : Ω) : w o*(Y o)^2=∑ j∈J,∑ l∈J,w o*I o j*I o l := by
    simp only [← mul_sum]
    rw [← sum_mul,← mul_sum]; dsimp only [Y]; ring
  have var : (∑ o,w o*(Y o)^2)≤ m^2+m := by
    calc
      _ = ∑ j∈J,∑ l∈J,∑ o,w o*I o j*I o l := by
        simp_rw [term]; rw [sum_comm]
        exact sum_congr rfl (fun j _ => sum_comm)
      _ ≤ ∑ j∈J,∑ l∈J,(x j*x l+(if l=j then x j else 0)) :=
        sum_le_sum fun j hj => sum_le_sum fun l hl => h₂ j hj l hl
      _ = _ := by
        have row (j : V) (hj : j∈J) : (∑ l∈J,(x j*x l+(if l=j then x j else 0)))=x j*m+x j := by
          simp [m,sum_add_distrib,← mul_sum,hj]
        rw [sum_congr rfl row,sum_add_distrib,← sum_mul]; dsimp only [m]; ring
  refine ⟨E,?_⟩
  have row (o : Ω) : w o*(Y o-m)^2=w o*(Y o)^2-(2*m)*(w o*Y o)+m^2*w o := by ring
  change (∑ o,w o*(Y o-m)^2)≤ m
  simp only [row,sum_add_distrib,sum_sub_distrib,← mul_sum,E,h₀]
  linarith only [var]

theorem three_wise_active_conditional_count_variance {V : Type*} [Fintype V] [DecidableEq V]
    (x : V → ℝ) (μ : Finset V → ℝ) (i : V) (hi : 0<x i)
    (hI : ∀ J : Finset V, J.card≤ 3 →
      (∑ R ∈ univ.filter (fun R => J⊆R),μ R)=∏ j∈J,x j) :
    let ν := fun R : Finset V => if i∈R then μ R/x i else 0
    let Y := fun R : Finset V => ((R.erase i).card:ℝ)
    let m := ∑ j∈univ.erase i,x j
    (∑ R,ν R)=1 ∧ (∑ R,ν R*Y R)=m ∧ (∑ R,ν R*(Y R-m)^2)≤ m := by
  classical
  let ν := fun R : Finset V => if i∈R then μ R/x i else 0
  let I := fun (R : Finset V) j => if j∈R then (1:ℝ) else 0
  let T := univ.erase i
  have moments (J : Finset V) (hout : i∉J) (hs : J.card≤ 2) :
      (∑ R : Finset V,if J⊆R then ν R else 0)=∏ j∈J,x j := by
    have h := hI (insert i J) (by rw [card_insert_of_notMem hout]; omega)
    have row (R : Finset V) : (if J⊆R then ν R else 0)=(if insert i J⊆R then μ R else 0)/x i := by
      by_cases hr : i∈R <;> by_cases hJ : J⊆R <;> simp [ν,insert_subset_iff,hr,hJ]
    simp_rw [row]
    rw [← sum_div,← sum_filter,h,prod_insert hout,mul_div_cancel_left₀ _ hi.ne']
  have mass : (∑ R,ν R)=1 := by simpa using moments ∅ (by simp) (by simp)
  have E (j : V) (hj : j∈T) : (∑ R,ν R*I R j)=x j := by
    have hji := (mem_erase.mp hj).1
    have h := moments {j} (by simp [Ne.symm hji]) (by simp)
    simpa only [I,mul_ite,mul_one,mul_zero,singleton_subset_iff,prod_singleton] using h
  have pair (j : V) (hj : j∈T) (l : V) (hl : l∈T) :
      (∑ R,ν R*I R j*I R l)≤ x j*x l+(if l=j then x j else 0) := by
    by_cases he : l=j
    · subst l
      have row (R : Finset V) : ν R*I R j*I R j=ν R*I R j := by by_cases h : j∈R <;> simp [I,h]
      simp_rw [row]; rw [E j hj]; simp only [if_true]; nlinarith only [sq_nonneg (x j)]
    · have hji := (mem_erase.mp hj).1
      have hli := (mem_erase.mp hl).1
      have h := moments {j,l} (by simp [Ne.symm hji,Ne.symm hli]) (by simp [Ne.symm he])
      have row (R : Finset V) : ν R*I R j*I R l=(if ({j,l}:Finset V)⊆R then ν R else 0) := by
        by_cases a : j∈R <;> by_cases b : l∈R <;> simp [I,insert_subset_iff,a,b]
      simp_rw [row]; rw [h,if_neg he,add_zero]
      simp [Ne.symm he]
  obtain ⟨hE,hV⟩ := finite_pair_moment_count_bound T ν I x mass E pair
  have Y (R : Finset V) : (∑ j∈T,I R j)=((R.erase i).card:ℝ) := by
    have seteq : T.filter (fun j => j∈R)=R.erase i := by ext a; simp [T,and_comm]
    simp only [I,sum_boole,seteq]
  simp_rw [Y] at hE hV
  exact ⟨mass,hE,hV⟩
