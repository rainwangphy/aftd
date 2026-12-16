import AFTD.Prelude
import AFTD.Kb.Physics.CradleResonanceCutoffBudget

/-!
# cradle_resonant_phase_trichotomy

Topic: classical_mechanics   Node: ecb26b9b6674

Provenance: helper lemma. OP-3551, uniform component contrast for the inverse construction of arXiv:2008.01685, Sections III–V. Use three logarithmic centers for aJ=1, bJ³=1 and bJ²=a. Apply the cutoff budget, then show that noncolliding modes satisfy the second alternative using the distance to the bottom scale.

For arbitrary real u, integer j(m), real b(m), and natural L, choose cutoffs k(l) for l≤L with sum of 2⁻ᵏ at most 1024000 and both endpoint distances at least 1024k. Put J²=2ˡ, J positive and Q=2^(256k), so J≥Q². At a positive cutoff, for 0<|m|≤2^(4k) and |b(m)|J²Q²≤1, let r=|u+m√2−j(m)|J and c=|b(m)|J³. Either both r and c are at most 1/Q, or one is at least Q and at least Q times the other.
-/

open Finset
set_option maxHeartbeats 4200000
set_option maxRecDepth 3200
namespace CradleTransition
open Real

noncomputable def center (a b : ℝ) (p : ℕ) : ℝ :=
  2*(log b-log a)/((p:ℝ)*log 2)

theorem gap {l k p : ℕ} {a b J : ℝ} (pa : 0 ≤ a) (pb : 0 ≤ b)
    (pp : 1 ≤ p) (pj : 0 < J) (ej : J^2=2^l)
    (far : 1024*(k:ℝ) ≤ |(l:ℝ)-center a b p|) :
    2^(256*k)*(a*J^p) ≤ b ∨ 2^(256*k)*b ≤ a*J^p := by
  rcases pa.eq_or_lt with e|ha
  · left; rw [← e,zero_mul,mul_zero]; exact pb
  rcases pb.eq_or_lt with e|hb
  · right; rw [← e,mul_zero]; positivity
  have log2 : 0 < log 2 := Real.log_pos (by norm_num)
  have pj' : 2*log J = (l:ℝ)*log 2 := by
    have := congrArg Real.log ej
    simpa [Real.log_pow] using this
  have hp : (1:ℝ) ≤ p := by exact_mod_cast pp
  have pos : 0 < (p:ℝ)*log 2 := by positivity
  have e := mul_le_mul_of_nonneg_right far pos.le
  rw [← abs_of_pos pos,← abs_mul] at e
  rw [abs_of_pos pos,sub_mul,center,div_mul_cancel₀ _ pos.ne'] at e
  have eq : (l:ℝ)*(p*log 2)=2*(p:ℝ)*log J := by
    linear_combination -(p:ℝ) * pj'
  rw [eq] at e
  have hh : 512*(k:ℝ)*log 2 ≤ 1024*(k:ℝ)*(p*log 2) := by
    have : 0 ≤ (2*(p:ℝ)-1)*(k*log 2) := mul_nonneg (by linarith) (by positivity)
    linarith
  rcases le_abs.mp (hh.trans e) with h|h
  · right
    rw [← Real.log_le_log_iff (by positivity) (by positivity),
      log_mul (by positivity) hb.ne',log_mul ha.ne' (by positivity),log_pow,log_pow]
    push_cast
    linarith
  · left
    rw [← Real.log_le_log_iff (by positivity) hb,
      log_mul (by positivity) (by positivity),log_mul ha.ne' (by positivity),log_pow,log_pow]
    push_cast
    linarith

theorem levels {r c Q : ℝ} (pr : 0 ≤ r) (pc : 0 ≤ c) (pq : 1 ≤ Q)
    (hr : Q*r ≤ 1 ∨ Q*1 ≤ r) (hc : Q*c ≤ 1 ∨ Q*1 ≤ c)
    (h : Q*c ≤ r ∨ Q*r ≤ c) :
    (Q*r ≤ 1 ∧ Q*c ≤ 1) ∨ (Q ≤ r ∧ Q*c ≤ r) ∨ (Q ≤ c ∧ Q*r ≤ c) := by
  have rr : r ≤ Q*r := le_mul_of_one_le_left pr pq
  have cc : c ≤ Q*c := le_mul_of_one_le_left pc pq
  rcases hr with hr|hr <;> rcases hc with hc|hc <;> rcases h with h|h
  all_goals first | exact Or.inl ⟨by linarith,by linarith⟩ |
    exact Or.inr (Or.inl ⟨by linarith,by linarith⟩) | exact Or.inr (Or.inr ⟨by linarith,by linarith⟩)

theorem big {k : ℕ} (hk : 0 < k) : 100*(2:ℝ)^(8*k) ≤ 2^(256*k) := by
  calc
    _ ≤ 2^7*(2:ℝ)^(8*k) := by gcongr; norm_num
    _ ≤ _ := by rw [← pow_add]; exact pow_le_pow_right₀ (by norm_num) (by omega)

end CradleTransition
open CradleTransition

theorem cradle_resonant_phase_trichotomy (L : ℕ) (u : ℝ) (j : ℤ → ℤ) (b : ℤ → ℝ) :
    ∃ k : ℕ → ℕ, (∑ l ∈ Finset.range (L+1), (1:ℝ)/2^(k l)) ≤ 1024000 ∧
      ∀ l ≤ L, 1024*k l ≤ l ∧ 1024*k l ≤ L-l ∧
      ∀ J : ℝ, 0 < J → J^2 = 2^l →
        let Q := (2:ℝ)^(256*k l)
        Q^2 ≤ J ∧ (0 < k l → ∀ m : ℤ, m ≠ 0 → |m| ≤ (2:ℤ)^(4*k l) →
          |b m| *J^2*Q^2 ≤ 1 →
          let r := |u+(m:ℝ)*Real.sqrt 2-(j m:ℝ)| *J
          let c := |b m| *J^3
          (Q*r ≤ 1 ∧ Q*c ≤ 1) ∨ (Q ≤ r ∧ Q*c ≤ r) ∨ (Q ≤ c ∧ Q*r ≤ c)) := by
  let a (m : ℤ) := |u+(m:ℝ)*Real.sqrt 2-(j m:ℝ)|
  let C := fun m => ![center (a m) 1 1,center |b m| 1 3,center |b m| (a m) 2]
  obtain ⟨k,s,h⟩ := cradle_resonance_cutoff_budget L 1024 (by norm_num) u C
  refine ⟨k,by norm_num at s ⊢; exact s,?_⟩
  intro l hl
  obtain ⟨near,top,far⟩ := h l hl
  refine ⟨near,top,?_⟩
  intro J pj ej Q
  have pq : 1 ≤ Q := one_le_pow₀ (by norm_num)
  have pq' : 0 < Q := by linarith
  have hj : Q^2 ≤ J := by
    apply le_of_sq_le_sq _ pj.le
    unfold Q
    rw [ej,← pow_mul,← pow_mul]
    exact pow_le_pow_right₀ (by norm_num) (by omega)
  refine ⟨hj,?_⟩
  intro hk m mz mm small r c
  change (Q*(a m*J) ≤ 1 ∧ Q*c ≤ 1) ∨ (Q ≤ a m*J ∧ Q*c ≤ a m*J) ∨
    (Q ≤ c ∧ Q*(a m*J) ≤ c)
  by_cases close : a m ≤ 1/(100*2^(8*k l))
  · have he := far m mz mm ⟨j m,close⟩
    norm_num [C, Matrix.cons_val] at he
    have h0 := gap (abs_nonneg _) (by norm_num : (0:ℝ) ≤ 1) (by norm_num : 1 ≤ (1:ℕ)) pj ej (he 0)
    have h1 := gap (abs_nonneg _) (by norm_num : (0:ℝ) ≤ 1) (by norm_num : 1 ≤ (3:ℕ)) pj ej (he 1)
    have h2 := gap (abs_nonneg _) (abs_nonneg _) (by norm_num : 1 ≤ (2:ℕ)) pj ej (he 2)
    rw [pow_one] at h0
    refine levels (mul_nonneg (abs_nonneg _) pj.le) (by unfold c; positivity) pq h0 h1 ?_
    rcases h2 with e|e
    · left
      unfold c Q
      linarith only [mul_le_mul_of_nonneg_right e pj.le]
    · right
      unfold c Q
      linarith only [mul_le_mul_of_nonneg_right e pj.le]
  · have hq : 1 ≤ a m * Q := by
      apply (div_le_iff₀ pq').mp
      exact (one_div_le_one_div_of_le (by positivity) (big hk)).trans (le_of_not_ge close)
    right; left
    constructor
    · calc
        Q ≤ a m*Q*Q := le_mul_of_one_le_left pq'.le hq
        _ = a m*Q^2 := by ring
        _ ≤ _ := mul_le_mul_of_nonneg_left hj (abs_nonneg _)
    · apply le_of_mul_le_mul_right _ pq'
      unfold c
      linarith only [mul_le_mul_of_nonneg_right small pj.le,
        mul_le_mul_of_nonneg_right hq pj.le]
