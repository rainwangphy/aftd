import AFTD.Prelude
import AFTD.Kb.Physics.CradleBackwardWindowSum

/-!
# cradle_trial_window_indices

Topic: classical_mechanics   Node: 002c3817da6f

Provenance: helper lemma. OP-3551, uniform component contrast for the inverse construction of arXiv:2008.01685, Sections III–V. Use (2M+1)²≤9M²≤9J/M. The intersection of the two core inequalities forces M≥10⁸. All labels in a meeting window are within twice its length of the witness label. Cast the integer inequalities to the reals and use field_simp and linarith.

Let M≥1 be integral with M¹²⁸≤J, MJ≤n. A label j between 10⁸J/M and MJ/10⁸ is at least twice L=(2M+1)². Any L-term block on one parity containing j ends by n and has all its labels between 10⁷J/M and MJ/10⁷.
-/

open Finset

theorem cradle_trial_window_indices {n M k h : ℕ} {J : ℝ} (pM : 1 ≤ M)
    (big : (M:ℝ)^128 ≤ J) (small : (M:ℝ)*J ≤ n) (ph : h ≤ 1)
    (j : Fin (n+1)) (lo : 10^8*J/(M:ℝ) ≤ j.val) (hi : (j.val:ℝ) ≤ M*J/10^8) :
    let L := (2*M+1)^2
    2*L ≤ j.val ∧ ∀ l ∈ Finset.Ico k (k+L), j.val=2*l+h →
      2*(k+L-1)+h ≤ n ∧
      ∀ r ∈ Finset.Ico k (k+L), 10^7*J/(M:ℝ) ≤ (↑(2*r+h:ℕ):ℝ) ∧
        (↑(2*r+h:ℕ):ℝ) ≤ M*J/10^7 := by
  intro L
  have m1 : (1:ℝ) ≤ M := by exact_mod_cast pM
  have mp : (0:ℝ) < M := by linarith
  have jp : 0 < J := lt_of_lt_of_le (by positivity) big
  have b : (L:ℝ)*M ≤ 9*J := by
    have b' : ((2:ℝ)*M+1)^2 ≤ (3*M)^2 := pow_le_pow_left₀ (by positivity) (by linarith) 2
    have c : (M:ℝ)^3 ≤ J := (pow_le_pow_right₀ m1 (by decide : 3 ≤ 128)).trans big
    unfold L;push_cast
    linarith only [mul_le_mul_of_nonneg_right b' mp.le,c]
  have bl : (L:ℝ) ≤ 9*J/M := (le_div_iff₀ mp).mpr b
  have a : 10^8*J/M ≤ (j.val:ℝ) := lo
  have lt : (2:ℝ)*L ≤ j.val := by
    linarith only [bl,a,show 0 ≤ J/M by positivity,
      show 9*J/M=9*(J/M) by ring,show 10^8*J/M=10^8*(J/M) by ring]
  have short : (2:ℝ)*L ≤ (j.val:ℝ)/2 := by
    linarith only [bl,a,show 0 ≤ J/M by positivity,
      show 9*J/M=9*(J/M) by ring,show 10^8*J/M=10^8*(J/M) by ring]
  refine ⟨by exact_mod_cast lt,?_⟩
  intro l hl eq
  rw [mem_Ico] at hl
  have w (r : ℕ) (hr : r ∈ Ico k (k+L)) :
      10^7*J/(M:ℝ) ≤ (↑(2*r+h:ℕ):ℝ) ∧ (↑(2*r+h:ℕ):ℝ) ≤ M*J/10^7 := by
    rw [mem_Ico] at hr
    have u : (j.val:ℝ) ≤ (↑(2*r+h:ℕ):ℝ)+2*L := by
      exact_mod_cast (show j.val ≤ 2*r+h+2*L by omega)
    have v : (↑(2*r+h:ℕ):ℝ) ≤ (j.val:ℝ)+2*L := by
      exact_mod_cast (show 2*r+h ≤ j.val+2*L by omega)
    constructor
    · linarith only [u,short,lo,show 10^8*J/M=10*(10^7*J/M) by ring,
        show 0 ≤ 10^7*J/M by positivity]
    linarith only [v,short,hi,show 0 ≤ (j.val:ℝ) by positivity]
  refine ⟨?_,w⟩
  have last := (w (k+L-1) (mem_Ico.mpr (by omega))).2
  have t : (↑(2*(k+L-1)+h:ℕ):ℝ) ≤ n := by linarith [show 0 ≤ (n:ℝ) by positivity]
  exact_mod_cast t
