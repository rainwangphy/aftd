import AFTD.Prelude

/-!
# condorcet_clock_prefix_compression

Topic: social_choice   Node: ed53da279065

Provenance: helper lemma. OP-4157, IN-2704. Direct finite prefix comparison for condorcet_clock_mixed_envelope. See state/campaigns/condorcet_four_tools/clock_band.md. Experiments 77039 and 77041 showed why the common time matters.

Over finitely many ticks of size h strictly between zero and one let each of finitely many x coordinates start at one and move a fraction h toward the current z, where each z is nondecreasing in time and between zero and x. With all terminal x held fixed, the sum over ticks of h times the product of x minus h times the product of z can only increase if z is replaced by a constant vector c chosen to reach the same terminal state. Its entries lie between zero and the corresponding terminal z.
-/

set_option maxHeartbeats 3000000
set_option maxRecDepth 20000

open Finset
namespace ClockPrefix
noncomputable section
set_option maxHeartbeats 3000000

def line (h c : ℝ) (j : ℕ) := (1-h)^j + (1-(1-h)^j)*c

lemma line_next (h c : ℝ) (j : ℕ) :
    line h c (j+1) = (1-h)*line h c j + h*c := by
  simp only [line,pow_succ]
  ring

lemma compress (h : ℝ) (pos : 0 < h) (small : h < 1) (n : ℕ)
    (x z : ℕ → ℝ) (init : x 0 = 1)
    (bound : ∀ j ≤ n, 0 ≤ z j ∧ z j ≤ x j ∧ x j ≤ 1)
    (inc : ∀ j < n, z j ≤ z (j+1))
    (step : ∀ j < n, x (j+1) = (1-h)*x j + h*z j) :
    ∃ c, 0 ≤ c ∧ c ≤ z n ∧ x n = line h c n ∧
      ∀ j ≤ n, x j ≤ line h c j ∧ c ≤ line h c j := by
  have a := sub_pos.mpr small
  have mono (j k : ℕ) (jk : j ≤ k) (kn : k ≤ n) : z j ≤ z k := by
    induction k, jk using Nat.le_induction with
    | base => exact le_rfl
    | succ k _ ih => exact (ih (by omega)).trans (inc k kn)
  have limits (j : ℕ) (jn : j ≤ n) :
      (1-h)^j ≤ x j ∧ x j ≤ line h (z n) j := by
    induction j with
    | zero => simp [init,line]
    | succ j ih =>
      have f := ih (by omega)
      rw [step j jn, line_next,pow_succ']
      exact ⟨le_add_of_le_of_nonneg (mul_le_mul_of_nonneg_left f.1 a.le)
        (mul_nonneg pos.le (bound j (by omega)).1),
        add_le_add (mul_le_mul_of_nonneg_left f.2 a.le)
          (mul_le_mul_of_nonneg_left (mono j n (by omega) le_rfl) pos.le)⟩
  obtain ⟨c,hc,hz,eq⟩ : ∃ c, 0 ≤ c ∧ c ≤ z n ∧ x n = line h c n := by
    by_cases nn : n=0
    · subst n
      exact ⟨0,le_rfl,(bound 0 le_rfl).1,by simp [line,init]⟩
    have r : 0 < 1-(1-h)^n :=
      sub_pos.mpr (pow_lt_one₀ a.le (by linarith) nn)
    refine ⟨(x n-(1-h)^n)/(1-(1-h)^n),
      div_nonneg (sub_nonneg.mpr (limits n le_rfl).1) r.le,?_,?_⟩
    · apply (div_le_iff₀ r).mpr
      have v := (limits n le_rfl).2
      unfold line at v
      linarith only [v]
    · unfold line
      rw [mul_div_cancel₀ _ r.ne']
      ring
  refine ⟨c,hc,hz,eq,?_⟩
  intro j jn
  constructor
  · by_cases b : z j ≤ c
    · induction j with
      | zero => simp [init,line]
      | succ j ih =>
        rw [step j jn,line_next]
        have zj := (inc j jn).trans b
        exact add_le_add (mul_le_mul_of_nonneg_left (ih (by omega) zj) a.le)
          (mul_le_mul_of_nonneg_left zj pos.le)
    · by_contra! fail
      have persist (k : ℕ) (jk : j ≤ k) (kn : k ≤ n) : line h c k < x k := by
        induction k, jk using Nat.le_induction with
        | base => exact fail
        | succ k jk ih =>
          rw [step k kn,line_next]
          exact add_lt_add_of_lt_of_le (mul_lt_mul_of_pos_left (ih (by omega)) a)
            (mul_le_mul_of_nonneg_left ((le_of_not_ge b).trans (mono j k jk (by omega))) pos.le)
      exact (persist n jn le_rfl).ne eq.symm
  · have cn := hz.trans ((bound n le_rfl).2.1.trans (bound n le_rfl).2.2)
    unfold line
    linarith only [mul_nonneg (pow_nonneg a.le j) (sub_nonneg.mpr cn)]

lemma swap (h c : ℝ) (pos : 0 < h) (n : ℕ) (x z A B : ℕ → ℝ)
    (init : x 0 = 1) (last : x n = line h c n)
    (le : ∀ j ≤ n, x j ≤ line h c j)
    (step : ∀ j < n, x (j+1) = (1-h)*x j + h*z j)
    (ab : ∀ j < n, B j ≤ A j) (mono : ∀ j < n, B j ≤ B (j+1)) :
    ∑ j ∈ range n, h*(A j*x j - B j*z j) ≤
    ∑ j ∈ range n, h*(A j*line h c j - B j*c) := by
  let P (j : ℕ) := B j * (line h c j - x j)
  have one (j : ℕ) (jn : j < n) :
      h*(A j*x j - B j*z j) + (P j-P (j+1)) ≤ h*(A j*line h c j - B j*c) := by
    have t := mul_le_mul_of_nonneg_right (mono j jn) (sub_nonneg.mpr (le (j+1) jn))
    have s := mul_nonneg (mul_nonneg pos.le (sub_nonneg.mpr (ab j jn)))
      (sub_nonneg.mpr (le j jn.le))
    unfold P
    linarith only [s,t,congrArg (fun a => B j*a) (step j jn),congrArg (fun a => B j*a) (line_next h c j)]
  have q := sum_le_sum (s:=range n) (fun j hj => one j (mem_range.mp hj))
  rw [sum_add_distrib,sum_range_sub'] at q
  have p0 : P 0=0 := by simp [P,line,init]
  have pn : P n=0 := by simp [P,last]
  simpa only [pn,p0,sub_zero,add_zero] using q

variable {ι : Type}

lemma replace (h : ℝ) (pos : 0 < h) (n : ℕ) (x z : ℕ → ι → ℝ)
    (init : ∀ i, x 0 i = 1)
    (bound : ∀ j ≤ n, ∀ i, 0 ≤ z j i ∧ z j i ≤ x j i ∧ x j i ≤ 1)
    (inc : ∀ j < n, ∀ i, z j i ≤ z (j+1) i)
    (step : ∀ j < n, ∀ i, x (j+1) i = (1-h)*x j i + h*z j i)
    (c : ι → ℝ) (cl : ∀ i, 0 ≤ c i)
    (last : ∀ i, x n i = line h (c i) n)
    (curve : ∀ i j, j ≤ n → x j i ≤ line h (c i) j ∧ c i ≤ line h (c i) j)
    (s : Finset ι) (A B : ℕ → ℝ) (nn : ∀ j ≤ n, 0 ≤ B j)
    (ab : ∀ j < n, B j ≤ A j) (mono : ∀ j < n, B j ≤ B (j+1)) :
    ∑ j ∈ range n, h*(A j*(∏ i ∈ s, x j i) - B j*∏ i ∈ s, z j i) ≤
    ∑ j ∈ range n, h*(A j*(∏ i ∈ s, line h (c i) j) - B j*∏ i ∈ s, c i) := by
  classical
  induction s using Finset.induction_on generalizing A B with
  | empty => simp
  | @insert i s hi ih =>
    have a := ih (fun j => A j*x j i) (fun j => B j*z j i)
      (fun j v => mul_nonneg (nn j v) (bound j v i).1)
      (fun j v => mul_le_mul (ab j v) (bound j v.le i).2.1 (bound j v.le i).1
        ((nn j v.le).trans (ab j v)))
      (fun j v => mul_le_mul (mono j v) (inc j v i) (bound j v.le i).1 (nn (j+1) v))
    have cp : 0 ≤ ∏ k ∈ s, c k := prod_nonneg fun k _ => cl k
    have b := swap h (c i) pos n (fun j => x j i) (fun j => z j i)
      (fun j => A j * ∏ k ∈ s, line h (c k) j)
      (fun j => B j * ∏ k ∈ s, c k)
      (init i) (last i) (fun j v => (curve i j v).1) (fun j v => step j v i)
      (fun j v => mul_le_mul (ab j v)
        (prod_le_prod (fun k _ => cl k) (fun k _ => (curve k j v.le).2)) cp
        ((nn j v.le).trans (ab j v)))
      (fun j v => mul_le_mul_of_nonneg_right (mono j v) cp)
    simp only [prod_insert hi]
    refine le_trans ?_ (a.trans (le_trans ?_ (b.trans ?_)))
    all_goals
      apply sum_le_sum
      intro j _
      exact le_of_eq (by ring)
end
end ClockPrefix

open ClockPrefix

theorem condorcet_clock_prefix_compression {ι : Type} [Fintype ι]
    (h : ℝ) (pos : 0 < h) (small : h < 1) (n : ℕ) (x z : ℕ → ι → ℝ)
    (init : ∀ i, x 0 i = 1)
    (bound : ∀ j ≤ n, ∀ i, 0 ≤ z j i ∧ z j i ≤ x j i ∧ x j i ≤ 1)
    (inc : ∀ j < n, ∀ i, z j i ≤ z (j+1) i)
    (step : ∀ j < n, ∀ i, x (j+1) i = (1-h)*x j i + h*z j i) :
    ∃ c : ι → ℝ, (∀ i, 0 ≤ c i ∧ c i ≤ z n i ∧ x n i = ClockPrefix.line h (c i) n) ∧
      (∑ j ∈ range n, h*((∏ i, x j i) - ∏ i, z j i)) ≤
        ∑ j ∈ range n, h*((∏ i, ClockPrefix.line h (c i) j) - ∏ i, c i) := by
  choose c hc he hlast hf using fun i => ClockPrefix.compress h pos small n
    (fun j => x j i) (fun j => z j i) (init i) (fun j m => bound j m i)
    (fun j m => inc j m i) (fun j m => step j m i)
  refine ⟨c,fun i => ⟨hc i,he i,hlast i⟩,?_⟩
  simpa only [one_mul] using ClockPrefix.replace h pos n x z init bound inc step c hc hlast hf
    univ (fun _ => 1) (fun _ => 1) (fun _ _ => zero_le_one)
    (fun _ _ => le_rfl) (fun _ _ => le_rfl)
