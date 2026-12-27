import AFTD.Prelude
import AFTD.Kb.GameTheoryEconomics.CondorcetObliviousSubmass

/-!
# condorcet_oblivious_ordered_layers

Topic: social_choice   Node: 8f47c0bdcfe0

Provenance: original. Related work: IN-2930, OP-4157. The independent sampling argument in https://arxiv.org/pdf/2506.22133 and https://arxiv.org/pdf/2606.14666 motivates this separate question on fixed recipes. See state/campaigns/condorcet_oblivious_sampling_ceiling/ordered.md for the conditional rank model and experiments 83483 and 83610. The claim concerns inequalities for rank distributions, without deterministic realization.

Let t be positive real with 4t³=1, n natural, I a finite type, and R a relation on I such that R x y or R y x for every x,y. State weights p are nonnegative reals summing to one. Let u be a nondecreasing real sequence on the natural numbers, zero at 0 and one at n. For k in Fin 4 and x in I, F k x is a nondecreasing sequence with all entries in [0,1], equal to one at n. For every i,k the weighted sum over x of F k x i is u i. If R x y then for all k,i, F k x i≤F k y i. There are nondecreasing sequences H x in [0,1], zero at 0 and one at n, with weighted sum u i at every i. For each i,x, H x i is at most the product of F k x i over k plus 3t/4. Also R x y implies H x i≤H y i for every i.
-/

open Finset
set_option maxHeartbeats 3200000

theorem condorcet_oblivious_ordered_layers
    {I : Type} [Fintype I] (t : ℝ) (ht : 0 < t) (hc : 4*t^3 = 1)
    (n : ℕ) (R : I → I → Prop) (total : ∀ x y, R x y ∨ R y x)
    (p : I → ℝ) (hp : ∀ x, 0 ≤ p x) (ps : ∑ x, p x = 1)
    (u : ℕ → ℝ) (mu : Monotone u) (u0 : u 0 = 0) (un : u n = 1)
    (F : Fin 4 → I → ℕ → ℝ) (mf : ∀ k x, Monotone (F k x))
    (hf : ∀ k x i, 0 ≤ F k x i ∧ F k x i ≤ 1)
    (fn : ∀ k x, F k x n = 1)
    (cal : ∀ i k, ∑ x, p x * F k x i = u i)
    (ord : ∀ x y, R x y → ∀ k i, F k x i ≤ F k y i) :
    ∃ H : I → ℕ → ℝ,
      (∀ x, Monotone (H x) ∧ H x 0 = 0 ∧ H x n = 1) ∧
      (∀ x i, 0 ≤ H x i ∧ H x i ≤ 1) ∧
      (∀ i, ∑ x, p x * H x i = u i) ∧
      (∀ i x, H x i ≤ (∏ k, F k x i) + 3*t/4) ∧
      (∀ x y, R x y → ∀ i, H x i ≤ H y i) := by
  classical
  let D (i : ℕ) (x : I) := (∏ k, F k x i) + 3*t/4
  let C (i : ℕ) (x : I) := min 1 (D i x)
  let E (i : ℕ) := ∑ x, p x * C i x
  have mc (i j) (h : i ≤ j) (x : I) : C i x ≤ C j x :=
    min_le_min le_rfl (add_le_add (prod_le_prod (fun k _ => (hf k x i).1)
      (fun k _ => mf k x h)) le_rfl)
  have co (i x y) (h : R x y) : C i x ≤ C i y :=
    min_le_min le_rfl (add_le_add (prod_le_prod (fun k _ => (hf k x i).1)
      (fun k _ => ord x y h k i)) le_rfl)
  have cp (i x) : 0 ≤ C i x := le_min zero_le_one
    (add_nonneg (prod_nonneg fun k _ => (hf k x i).1) (by positivity))
  have cn (x) : C n x = 1 := by
    simp only [C,D,fn,prod_const_one]
    exact min_eq_left (by linarith)
  have en : E n = 1 := by simp [E,cn,ps]
  have room (i) : u i ≤ E i := by
    let q (x : I) := if D i x ≤ 1 then p x else 0
    have qp (x : I) : 0 ≤ q x := by unfold q; split; exact hp x; exact le_rfl
    obtain ⟨k,hk⟩ := condorcet_oblivious_submass t ht hc q qp
      (fun k x => F k x i) (fun k x => (hf k x i).1) (fun x y =>
        (total x y).imp (fun h k => ord x y h k i) (fun h k => ord y x h k i))
    have row (x : I) : p x * F k x i + q x * D i x ≤
        p x * C i x + q x * F k x i := by
      unfold C q
      split_ifs with h
      · rw [min_eq_right h,add_comm]
      · rw [min_eq_left (le_of_not_ge h),zero_mul,zero_mul,mul_one]
        exact add_le_add (mul_le_of_le_one_right (hp x) (hf k x i).2) le_rfl
    have all := sum_le_sum (s:=univ) fun x _ => row x
    rw [sum_add_distrib, sum_add_distrib, cal i k] at all
    change (∑ x, q x * F k x i) ≤ ∑ x, q x * D i x at hk
    unfold E
    linarith only [hk, all]
  let a (i : ℕ) := if E (i+1) = u (i+1) then (1:ℝ)
    else (u (i+1)-u i)/(E (i+1)-u i)
  have good (i) : 0 ≤ a i ∧ 0 ≤ 1-a i ∧
      (1-a i)*u i + a i*E (i+1) = u (i+1) := by
    have h := mu (Nat.le_succ i)
    unfold a
    split_ifs with e
    · simp [e]
    have lt := lt_of_le_of_ne (room (i+1)) (Ne.symm e)
    have l : 0 < E (i+1)-u i := by linarith
    refine ⟨div_nonneg (sub_nonneg.mpr h) l.le,
      sub_nonneg.mpr ((div_le_one l).mpr (by linarith)),?_⟩
    field_simp
    ring
  let H : ℕ → I → ℝ := Nat.rec (fun _ => 0) (fun i v x =>
    (1-a i)*v x + a i*C (i+1) x)
  have step (i x) : H (i+1) x = (1-a i)*H i x + a i*C (i+1) x := rfl
  have under (i x) : H i x ≤ C i x := by
    induction i with
    | zero => exact cp 0 x
    | succ i ih =>
      rw [step]
      linarith only [mul_le_mul_of_nonneg_left
        (ih.trans (mc i (i+1) (Nat.le_succ _) x)) (good i).2.1]
  have mon (x) : Monotone (fun i => H i x) := by
    apply monotone_nat_of_le_succ
    intro i
    rw [step]
    linarith only [mul_le_mul_of_nonneg_left
      ((under i x).trans (mc i (i+1) (Nat.le_succ _) x)) (good i).1]
  refine ⟨fun x i => H i x,?_,?_,?_,?_,?_⟩
  · intro x
    refine ⟨mon x,rfl,?_⟩
    have hn : n ≠ 0 := fun e => by rw [e,u0] at un; norm_num at un
    obtain ⟨j,rfl⟩ := Nat.exists_eq_succ_of_ne_zero hn
    have hj : a j = 1 := if_pos (en.trans un.symm)
    change H (j+1) x = 1
    rw [step,hj,cn]
    ring
  · intro x i
    exact ⟨mon x (Nat.zero_le i), (under i x).trans (min_le_left _ _)⟩
  · intro i
    induction i with
    | zero =>
      change (∑ x, p x * 0) = u 0
      simp [u0]
    | succ i ih =>
      have eq (x : I) : p x * H (i+1) x =
          (1-a i)*(p x * H i x) + a i*(p x * C (i+1) x) := by rw [step]; ring
      simp only [eq,sum_add_distrib,← mul_sum,ih]
      exact (good i).2.2
  · exact fun i x => (under i x).trans (min_le_right _ _)
  · intro x y h i
    induction i with
    | zero => exact le_rfl
    | succ i ih =>
      change H (i+1) x ≤ H (i+1) y
      rw [step,step]
      exact add_le_add (mul_le_mul_of_nonneg_left ih (good i).2.1)
        (mul_le_mul_of_nonneg_left (co (i+1) x y h) (good i).1)
