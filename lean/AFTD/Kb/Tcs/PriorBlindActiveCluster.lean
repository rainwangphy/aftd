import AFTD.Prelude
import AFTD.Kb.Tcs.PoissonTaylorWeightMoment
import AFTD.Kb.Tcs.PoissonTaylorWeightEqPartialExp
import AFTD.Kb.Tcs.PoissonTaylorWeight

/-!
# prior_blind_active_cluster

Topic: online_algorithms   Node: 81326167e6c2

Provenance: helper lemma. OP-3532, finite selector direction of prior_blind_exact_poisson_minimax_and_first_plateau_lattice_splitting.

For an activation probability x in [0,1] and a positive order t there is a law on counts 0 through t with mean one whose positive binomial moments through t, multiplied by x, equal the corresponding Poisson(x) moments.
-/

open Finset
set_option maxHeartbeats 2000000
private theorem pb_partial_nonneg (a : ℝ) (ha : 0 ≤ a) (ha' : a ≤ 1) (n : ℕ) :
    0 ≤ ∑ r ∈ range n, (-a)^r/(r.factorial:ℝ) := by
  induction n using Nat.strong_induction_on with
  | h n ih =>
    match n with
    | 0 => simp
    | 1 => simp
    | n+2 =>
      by_cases hn : Even n
      · rw [sum_range_succ, sum_range_succ, pow_succ,hn.neg_pow, Nat.factorial_succ]
        push_cast
        have h1 := ih n (by omega)
        have hh : 0 ≤ a^n/(n.factorial:ℝ) + a^n * -a / (((n:ℝ)+1)*n.factorial) := by
          field_simp
          nlinarith [mul_nonneg (show 0≤a^n by positivity) (show 0≤(n:ℝ)+1-a by linarith [Nat.cast_nonneg (α:=ℝ) n])]
        linarith
      · rw [sum_range_succ]
        have he : Even (n+1) := by simp [Nat.even_iff] at hn ⊢; omega
        rw [he.neg_pow]
        exact add_nonneg (ih (n+1) (by omega)) (by positivity)

theorem prior_blind_active_cluster (t : ℕ) (x : ℝ) (ht : 1 ≤ t) (hx : x ∈ Set.Icc 0 1) :
    ∃ p : Fin (t+1) → ℝ, (∀ a, 0 ≤ p a) ∧ (∑ a, p a) = 1 ∧
    (∑ a, p a * (a.val:ℝ)) = 1 ∧
    ∀ j : ℕ, 0 < j → j ≤ t →
      x * (∑ a, p a * (a.val.choose j:ℝ)) = x^j / j.factorial := by
  rcases hx with ⟨hx,hu⟩
  rcases hx.eq_or_lt with z|hp
  · subst x
    let u : Fin (t+1) := ⟨1,by omega⟩
    refine ⟨fun a => if a=u then 1 else 0, ?_, ?_, ?_, ?_⟩
    · intro a; dsimp; split <;> norm_num
    · simp
    · simp [ite_mul,u]
    · intro j hj _; simp [zero_pow hj.ne']
  let w (a : Fin (t+1)) := poisson_taylor_weight (t+1) x a
  have wp (a) : 0 ≤ w a := by
    dsimp [w]
    rw [poisson_taylor_weight_eq_partial_exp _ _ _ a.isLt]
    exact mul_nonneg (by positivity) (pb_partial_nonneg x hx hu _)
  have mom (j : ℕ) (hj : j ≤ t) :
      ∑ a, w a * (a.val.choose j:ℝ) = x^j / j.factorial := by
    simpa [w, ← Fin.sum_univ_eq_sum_range] using poisson_taylor_weight_moment (t+1) j x (by omega)
  have tot : ∑ a, w a = 1 := by simpa using mom 0 (by omega)
  have mean : ∑ a, w a * (a.val:ℝ) = x := by simpa using mom 1 ht
  let p (a : Fin (t+1)) := (w a - if a=0 then 1-x else 0)/x
  have id (j : ℕ) (hj : 0 < j) (jt : j ≤ t) :
      x * ∑ a, p a * (a.val.choose j:ℝ) = x^j/j.factorial := by
    rw [mul_sum, ← mom j jt]
    refine sum_congr rfl fun a _ => ?_
    by_cases az : a = 0
    · subst a; simp [Nat.choose_eq_zero_of_lt hj]
    · simp only [p,if_neg az,sub_zero]
      field_simp
  refine ⟨p,?_,?_,?_,id⟩
  · intro a
    apply div_nonneg _ hx
    split
    · next h =>
        subst a
        have lm : ∑ a, (if a=(0:Fin (t+1)) then 0 else w a) ≤ ∑ a, w a * (a.val:ℝ) := by
          refine sum_le_sum fun a _ => ?_
          split
          · exact mul_nonneg (wp a) (by positivity)
          · next h =>
            exact le_mul_of_one_le_right (wp a) (by exact_mod_cast (show 1 ≤ a.val from Nat.pos_of_ne_zero (fun e => h (Fin.ext e))))
        simp_rw [show ∀ a : Fin (t+1), (if a=0 then 0 else w a) = w a - (if a=0 then w 0 else 0) by
          intro a; split <;> simp_all only [sub_self,sub_zero]] at lm
        rw [sum_sub_distrib,tot,mean] at lm
        simp at lm
        linarith
    · simpa using wp a
  · simp only [p, ← sum_div, sum_sub_distrib,tot]
    simp [hp.ne']
  · have h := id 1 (by decide) ht
    simp at h
    exact mul_left_cancel₀ hp.ne' (h.trans (mul_one _).symm)
