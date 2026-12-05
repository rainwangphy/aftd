import AFTD.Prelude
import AFTD.Kb.Tcs.PriorBlindUniformContentionValue
import AFTD.Kb.Tcs.PriorBlindContentionMarkedCountUpper
import AFTD.Kb.Tcs.ExchangeableCountInclusion

/-!
# prior_blind_contention_conditional_count_certificate

Topic: online_algorithms   Node: 0acb66ca4be2

Provenance: original. Related work: OP-3053, proposed here following arXiv:2612.01408 and arXiv:2406.15876. The general large-capacity limit with unknown t-wise activation law is not stated in those papers.

Let N,k,t be natural numbers with k at most N+1 and t at least one. Fix 0<p<=1 with (N+1)p<=k. For a real sequence Q, suppose that on counts h from 0 to N its entries are nonnegative and p Q(h) is at most the Bin(N,p) probability of h. For each j from 0 to N with j<t, require that the sum of Q(h) times binom(h,j) over those counts equals binom(N,j) p^j. Then the universal prior-blind uniform contention value at order t and capacity k is at most the sum of Q(h) min(k,h+1)/(h+1) for h from 0 to N.
-/

open Finset

private theorem binomial_background_inclusion (N j : ℕ) (hj : j≤ N) (p : ℝ) :
    exchangeable_count_inclusion N j (fun h => p^h*(1-p)^(N-h))=p^j := by
  unfold exchangeable_count_inclusion
  rw [show N+1=j+(N-j+1) by omega,sum_range_add]
  have zero : (∑ h∈range j, if j≤ h then ((N-j).choose (h-j):ℝ)*(p^h*(1-p)^(N-h)) else 0)=0 := by
    exact sum_eq_zero (fun h hh => if_neg (Nat.not_le_of_lt (mem_range.mp hh)))
  rw [zero,zero_add]
  have row (h : ℕ) (hh : h∈range (N-j+1)) :
      (if j≤ j+h then ((N-j).choose (j+h-j):ℝ)*(p^(j+h)*(1-p)^(N-(j+h))) else 0)=
        p^j*(p^h*(1-p)^(N-j-h)*((N-j).choose h:ℝ)) := by
    rw [if_pos (Nat.le_add_right _ _),Nat.add_sub_cancel_left,pow_add,show N-(j+h)=N-j-h by omega]
    ring
  rw [sum_congr rfl row,← mul_sum,← add_pow]
  simp

theorem prior_blind_contention_conditional_count_certificate (N k t : ℕ) (hk : k≤ N+1) (ht₁ : 1≤ t)
    (p : ℝ) (hp : 0<p) (hp₁ : p≤ 1) (hcap : ((N+1:ℕ):ℝ)*p≤ k)
    (Q : ℕ → ℝ) (hQ : ∀ h≤ N,0≤ Q h)
    (hdom : ∀ h≤ N,p*Q h≤ (N.choose h:ℝ)*p^h*(1-p)^(N-h))
    (hmom : ∀ j≤ N,j<t → (∑ h∈range (N+1),Q h*(h.choose j:ℝ))=(N.choose j:ℝ)*p^j) :
    prior_blind_uniform_contention_value t k≤
      ∑ h∈range (N+1),Q h*((min k (h+1):ℕ)/((h:ℝ)+1)) := by
  classical
  let q := fun h => if h≤ N then Q h/(N.choose h:ℝ) else 0
  let b := fun h => p^h*(1-p)^(N-h)
  have den (h : ℕ) (hh : h≤ N) : (0:ℝ)<N.choose h := by exact_mod_cast Nat.choose_pos hh
  have qpos (h : ℕ) : 0≤ q h := by
    dsimp only [q]; split_ifs with hh
    · exact div_nonneg (hQ _ hh) (den _ hh).le
    · exact le_rfl
  have dom (h : ℕ) : p*q h≤ b h := by
    dsimp only [q,b]; split_ifs with hh
    · rw [← mul_div_assoc]; apply (div_le_iff₀ (den _ hh)).mpr
      linarith only [hdom h hh]
    · rw [mul_zero]; exact mul_nonneg (pow_nonneg hp.le _) (pow_nonneg (sub_nonneg.mpr hp₁) _)
  have moments (j : ℕ) (hj : j≤ N) (jt : j<t) : exchangeable_count_inclusion N j q=p^j := by
    have row (h : ℕ) (hh : h∈range (N+1)) :
        (if j≤ h then ((N-j).choose (h-j):ℝ)*q h else 0)=(Q h*(h.choose j:ℝ))/(N.choose j:ℝ) := by
      have hn : h≤ N := by have := mem_range.mp hh; omega
      by_cases jh : j≤ h
      · simp only [if_pos jh,q,if_pos hn]
        have id : (N.choose h:ℝ)*(h.choose j:ℝ)=(N.choose j:ℝ)*((N-j).choose (h-j):ℝ) := by exact_mod_cast Nat.choose_mul (n:=N) jh
        field_simp [(den h hn).ne',(den j hj).ne']
        linear_combination -Q h*id
      · simp [jh,Nat.choose_eq_zero_of_lt (Nat.lt_of_not_ge jh)]
    unfold exchangeable_count_inclusion
    rw [sum_congr rfl row,← sum_div,hmom j hj jt,mul_div_cancel_left₀ _ (den j hj).ne']
  have bound := prior_blind_contention_marked_count_upper N k t hk ht₁ p hp hp₁ hcap b q qpos dom
    (fun j hj _ => binomial_background_inclusion N j hj p) moments
  apply bound.trans_eq
  rw [sum_range_succ']
  simp only [_root_.min_zero,Nat.cast_zero,mul_zero,add_zero,zero_add]
  rw [sum_div]
  apply sum_congr rfl
  intro h hh
  have hn : h≤ N := by have := mem_range.mp hh; omega
  simp only [Nat.add_sub_cancel,q,if_pos hn]
  have id : (((N+1:ℕ):ℝ))*(N.choose h:ℝ)=((N+1).choose (h+1):ℝ)*((h:ℝ)+1) := by
    exact_mod_cast Nat.add_one_mul_choose_eq N h
  have npos : (0:ℝ)<(N+1:ℕ) := by positivity
  have hpos : (0:ℝ)<(h:ℝ)+1 := by positivity
  field_simp [(den h hn).ne',npos.ne',hpos.ne']
  linear_combination -(Q h*(min k (h+1):ℕ))*id
