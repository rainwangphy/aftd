import AFTD.Prelude
import AFTD.Kb.Physics.ProbabilisticTheoryOrderUnitSpace
import AFTD.Kb.Physics.ProbabilisticTheoryArchimedeanOrderUnitSpace
import AFTD.Kb.Physics.ProbabilisticTheoryInstArchimedeanOrderUnitSpaceReal
import AFTD.Kb.Physics.ProbabilisticTheoryOrderedVectorSpace

/-!
# op4040_alternating_midpoint

Topic: combinatorics   Node: dc489e8aa3de

Provenance: helper lemma. OP-4040. IN-2547. Mixed radial midpoint route for the distance potential question related to arXiv:2612.17520 and arXiv:2612.00830. Experiments 73075, 73090, 73124 and 73151.

Let F_n be a sequence of real functions on the positive ray with derivative of F_n equal to minus F_(n+1). Suppose F_n is nonnegative for n positive. For any finite positive arguments and real coefficients, the quadratic form with entries F_0 at pairwise arithmetic means is nonnegative provided either F_0 is nonnegative or the coefficients sum to zero.
-/

set_option maxHeartbeats 3200000
set_option maxRecDepth 4000
namespace RadialMidpoint
open Finset Filter Topology
variable (F : ℕ → ℝ → ℝ)
    (dF : ∀ n : ℕ, ∀ x : ℝ, 0 < x → HasDerivAt (F n) (-F (n+1) x) x)
    (pF : ∀ n : ℕ, ∀ x : ℝ, 0 < x → 0 ≤ F (n+1) x)

noncomputable def P (A : ℝ) (n j : ℕ) (x : ℝ) :=
  ∑ k ∈ range n, F (j+k) A / (k.factorial:ℝ) * x^k
noncomputable def R (A : ℝ) (n j : ℕ) (x : ℝ) := F j (A-x) - P F A n j x

lemma dP (A : ℝ) (n j : ℕ) (x : ℝ) :
    HasDerivAt (P F A (n+1) j) (P F A n (j+1) x) x := by
  have e : P F A (n+1) j = fun y =>
      (∑ k ∈ range n, F (j+(k+1)) A / ((k+1).factorial:ℝ) * y^(k+1)) + F j A := by
    funext y
    rw [P,sum_range_succ']
    simp
  rw [e]
  refine (HasDerivAt.fun_sum (u := range n) (A' := fun k => F (j+1+k) A /
    (k.factorial:ℝ) * x^k) ?_).add_const _
  intro k _
  convert! (hasDerivAt_pow (k+1) x).const_mul (F (j+(k+1)) A / ((k+1).factorial:ℝ)) using 1
  rw [Nat.factorial_succ,show j+1+k=j+(k+1) by omega,Nat.add_sub_cancel]
  push_cast
  field_simp

lemma r0 (A : ℝ) (n j : ℕ) : R F A (n+1) j 0 = 0 := by
  rw [R,P,sum_range_succ']
  simp

include dF in
lemma dR (A : ℝ) (n j : ℕ) (x : ℝ) (hx : x < A) :
    HasDerivAt (R F A (n+1) j) (R F A n (j+1) x) x := by
  have h := (dF j (A-x) (sub_pos.mpr hx)).comp x ((hasDerivAt_id' x).const_sub A)
  simpa only [Function.comp_def,neg_mul_neg,mul_one,R] using! h.sub (dP F A n j x)

lemma increasing {f g : ℝ → ℝ} {x : ℝ} (hx : 0 ≤ x)
    (h : ∀ y : ℝ, 0 ≤ y → y ≤ x → HasDerivAt f (g y) y ∧ 0 ≤ g y) :
    f 0 ≤ f x := by
  have on (y) (hy : y ∈ Set.Icc (0:ℝ) x) := h y hy.1 hy.2
  have mon := monotoneOn_of_deriv_nonneg (convex_Icc 0 x)
    (fun y hy => (on y hy).1.continuousAt.continuousWithinAt)
    (fun y hy => (on y (interior_subset hy)).1.differentiableAt.differentiableWithinAt)
    (fun y hy => by
      obtain ⟨e,p⟩ := on y (interior_subset hy)
      rwa [e.deriv])
  exact mon (Set.left_mem_Icc.mpr hx) (Set.right_mem_Icc.mpr hx) hx

include dF pF in
lemma bounds (A q : ℝ) (hq : 0 ≤ q) (hq' : q ≤ 1)
    (n j : ℕ) (x : ℝ) (hx : 0 ≤ x) (hA : x < A) (hj : 0 < n+j) :
    0 ≤ R F A n j (q*x) ∧ R F A n j (q*x) ≤ q^n*R F A n j x := by
  induction n generalizing x j with
  | zero =>
    have hx' : q*x ≤ x := mul_le_of_le_one_left hx hq'
    have hgt : 0 < A-x := sub_pos.mpr hA
    have e : F j (A-q*x) ≤ F j (A-x) := by
      let b := A-q*x
      have u := increasing (f := fun y => F j (b-y)) (g := fun y => F (j+1) (b-y))
        (sub_nonneg.mpr hx') (fun y _ hy => by
          have hy' : 0 < b-y := by unfold b; linarith
          refine ⟨?_,pF j _ hy'⟩
          simpa only [Function.comp_def,neg_mul_neg,mul_one] using
            (dF j (b-y) hy').comp y ((hasDerivAt_id' y).const_sub b))
      rwa [sub_zero,show b-(x-q*x)=A-x by unfold b; ring] at u
    obtain ⟨l,rfl⟩ : ∃ l, j=l+1 := ⟨j-1,by omega⟩
    simpa only [R,P,range_zero,sum_empty,sub_zero,pow_zero,one_mul] using
      And.intro (pF l (A-q*x) (by linarith)) e
  | succ n ih =>
    have hqA (y) (hy : 0 ≤ y) (hy' : y ≤ x) : q*y < A :=
      lt_of_le_of_lt ((mul_le_of_le_one_left hy hq').trans hy') hA
    let u (y : ℝ) := R F A (n+1) j (q*y)
    let u' (y : ℝ) := R F A n (j+1) (q*y)*q
    have du (y) (hy : 0 ≤ y) (hy' : y ≤ x) : HasDerivAt u (u' y) y := by
      simpa only [Function.comp_def,mul_one,u,u'] using
        (dR F dF A n j (q*y) (hqA y hy hy')).comp y ((hasDerivAt_id' y).const_mul q)
    have v := increasing (f := u) (g := u') hx (fun y hy hy' => ⟨du y hy hy',
      mul_nonneg (ih (j+1) y hy (hy'.trans_lt hA) (by omega)).1 hq⟩)
    have w := increasing (f := fun y => q^(n+1)*R F A (n+1) j y - u y)
        (g := fun y => q^(n+1)*R F A n (j+1) y - u' y) hx (fun y hy hy' => by
      refine ⟨((dR F dF A n j y (hy'.trans_lt hA)).const_mul _).sub (du y hy hy'),?_⟩
      have e := mul_le_mul_of_nonneg_right (ih (j+1) y hy (hy'.trans_lt hA) (by omega)).2 hq
      dsimp only [u']
      rw [pow_succ]
      linarith only [e])
    simp only [u,mul_zero,r0,sub_zero] at v w
    exact ⟨v,sub_nonneg.mp w⟩

include dF pF in
lemma approx (A x : ℝ) (hx : 0 ≤ x) (hA : x < A) :
    Tendsto (fun n : ℕ => P F A (n+1) 0 x) atTop (𝓝 (F 0 (A-x))) := by
  let y := (x+A)/2
  let q := x/y
  have hy : 0 < y := by unfold y; linarith
  have hy' : y < A := by unfold y; linarith
  have hq : 0 ≤ q := div_nonneg hx hy.le
  have hq' : q < 1 := (div_lt_one hy).mpr (by unfold y; linarith)
  have e : q*y = x := div_mul_cancel₀ _ hy.ne'
  have hb (n : ℕ) : 0 ≤ R F A (n+1) 0 x ∧
      R F A (n+1) 0 x ≤ q^(n+1)*(F 0 (A-y)-F 0 A) := by
    have h := bounds F dF pF A q hq hq'.le (n+1) 0 y hy.le hy' (by omega)
    rw [e] at h
    refine ⟨h.1,h.2.trans (mul_le_mul_of_nonneg_left ?_ (pow_nonneg hq _))⟩
    rw [R,P,sum_range_succ']
    simp only [Nat.zero_add,Nat.factorial_zero,Nat.cast_one,div_one,pow_zero,mul_one]
    exact sub_le_sub_left (le_add_of_nonneg_left (sum_nonneg fun k _ =>
      mul_nonneg (div_nonneg (pF k A (by linarith)) (by positivity)) (pow_nonneg hy.le _))) _
  have tend : Tendsto (fun n : ℕ => q^(n+1)*(F 0 (A-y)-F 0 A)) atTop (𝓝 0) := by
    simpa only [pow_succ,zero_mul] using
      ((tendsto_pow_atTop_nhds_zero_of_lt_one hq hq').mul_const q).mul_const (F 0 (A-y)-F 0 A)
  have t : Tendsto (fun n : ℕ => R F A (n+1) 0 x) atTop (𝓝 0) :=
    tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds tend (fun n => (hb n).1)
      (fun n => (hb n).2)
  simpa only [R,sub_sub_cancel,sub_zero] using t.const_sub (F 0 (A-x))

lemma gram {N : ℕ} (a u : Fin N → ℝ) (A : ℝ) (hA : 0 < A)
    (h : 0 ≤ F 0 A ∨ ∑ i, u i = 0) (pos : ∀ n, 0 ≤ F (n+1) A) (n : ℕ) :
    0 ≤ ∑ i, ∑ j, u i*u j * P F A n 0 (a i*a j/A) := by
  unfold P
  simp_rw [mul_sum]
  simp_rw [sum_comm (s := (univ : Finset (Fin N))) (t := range n)]
  apply sum_nonneg
  intro k _
  trans F k A / (k.factorial:ℝ) / A^k * (∑ i, u i * a i^k)^2
  · cases k with
    | zero =>
      simp only [Nat.factorial_zero,Nat.cast_one,pow_zero,mul_one,div_one]
      rcases h with h|h
      · exact mul_nonneg h (sq_nonneg _)
      · simp [h]
    | succ l => exact mul_nonneg (div_nonneg (div_nonneg (pos l) (by positivity))
        (pow_nonneg hA.le _)) (sq_nonneg _)
  apply le_of_eq
  rw [sq,sum_mul_sum]
  simp_rw [mul_sum]
  refine sum_congr rfl fun i _ => sum_congr rfl fun j _ => ?_
  rw [Nat.zero_add,div_pow,mul_pow]
  ring

include dF pF in
lemma scaled {N : ℕ} (a u : Fin N → ℝ) (A : ℝ) (hA : 0 < A)
    (ha : ∀ i, 0 ≤ a i) (h : ∀ i, a i < A)
    (hz : 0 ≤ F 0 A ∨ ∑ i, u i = 0) :
    0 ≤ ∑ i, ∑ j, u i*u j*F 0 (A-a i*a j/A) := by
  have lt (i j) : a i*a j/A < A := by
    rw [div_lt_iff₀ hA]
    exact mul_lt_mul_of_le_of_lt_of_nonneg_of_pos (h i).le (h j) (ha j) hA
  refine ge_of_tendsto' (tendsto_finsetSum _ fun i _ => tendsto_finsetSum _ fun j _ =>
    (approx F dF pF A _ (div_nonneg (mul_nonneg (ha i) (ha j)) hA.le) (lt i j)).const_mul (u i*u j)) ?_
  exact fun n => gram F a u A hA hz (fun k => pF k A hA) (n+1)
end RadialMidpoint

open Finset Filter Topology in
theorem op4040_alternating_midpoint {N : ℕ} (a u : Fin N → ℝ) (ha : ∀ i, 0 < a i)
    (F : ℕ → ℝ → ℝ)
    (dF : ∀ n : ℕ, ∀ x : ℝ, 0 < x → HasDerivAt (F n) (-F (n+1) x) x)
    (pF : ∀ n : ℕ, ∀ x : ℝ, 0 < x → 0 ≤ F (n+1) x)
    (h : (∀ x : ℝ, 0 < x → 0 ≤ F 0 x) ∨ ∑ i, u i = 0) :
    0 ≤ ∑ i, ∑ j, u i*u j * F 0 ((a i+a j)/2) := by
  have conv (i j) : Tendsto (fun A : ℝ => (a i+a j)/2 - (a i*a j/4)/A)
      atTop (𝓝 ((a i+a j)/2)) := by
    simpa using (tendsto_const_nhds (x := a i*a j/4)).div_atTop tendsto_id |>.const_sub ((a i+a j)/2)
  have t (i j) := ((dF 0 _ (half_pos (add_pos (ha i) (ha j)))).continuousAt.tendsto.comp
    (conv i j)).const_mul (u i*u j)
  refine ge_of_tendsto (tendsto_finsetSum _ fun i _ => tendsto_finsetSum _ fun j _ => t i j) ?_
  have large : ∀ᶠ A : ℝ in atTop, ∀ i, a i < A := eventually_all.mpr fun i => eventually_gt_atTop _
  filter_upwards [large,eventually_gt_atTop (0:ℝ)] with A hA hp
  let b := fun i => A-a i/2
  have e (i j) : (a i+a j)/2 - (a i*a j/4)/A = A-b i*b j/A := by
    unfold b; field_simp; ring
  simp only [Function.comp_apply,e]
  exact RadialMidpoint.scaled F dF pF b u A hp (fun i => by unfold b; linarith [hA i])
    (fun i => by unfold b; linarith [ha i]) (h.imp_left fun v => v A hp)
