import AFTD.Prelude
import AFTD.Kb.GameTheoryEconomics.CondorcetFourLocalGap
import AFTD.Kb.GameTheoryEconomics.CondorcetFoldStripFamily
import AFTD.Kb.GameTheoryEconomics.CondorcetFiniteFloorProfiles

/-!
# not_condorcet_four_fold_gap_4998

Topic: social_choice   Node: 7ab13928fff2

Provenance: helper lemma. OP-4157, the step from 12/25 to 1/2 on the local scoring route, 2026-12-22

There is no finite-radius four-child fold certificate with local gap parameter 4998, for any allowed choice of parameters. This would rule out only this route to opposition 1/2, not the question itself.
-/

set_option maxHeartbeats 550000
namespace LastStrip
lemma exp_bound (n : ℕ) (hn : 476 ≤ n) : 4*(21*(n+1))^28 ≤ 2^n := by
  induction n, hn using Nat.le_induction with
  | base => decide +kernel
  | succ n hn ih =>
    have e : 476*(21*(n+1+1)) ≤ 477*(21*(n+1)) := by omega
    have a := Nat.pow_le_pow_left e 28
    rw [mul_pow 476 _ 28,mul_pow 477 _ 28] at a
    have b : (477:ℕ)^28 ≤ 2*476^28 := by decide +kernel
    apply le_of_mul_le_mul_left _ (show 0 < (476:ℕ)^28 by positivity)
    calc
      _ = 4*(476^28*(21*(n+1+1))^28) := by ring
      _ ≤ 4*(477^28*(21*(n+1))^28) := Nat.mul_le_mul_left 4 a
      _ ≤ 4*((2*476^28)*(21*(n+1))^28) := Nat.mul_le_mul_left 4 (Nat.mul_le_mul_right _ b)
      _ = 476^28*(4*(21*(n+1))^28*2) := by ring
      _ ≤ _ := by rw [pow_succ 2 n]; exact Nat.mul_le_mul_left _ (Nat.mul_le_mul_right _ ih)
lemma width {N B : ℕ} (big : 10000 ≤ N) {u : ℕ → ℕ} (lo : ∀ i < N, B < u i)
    (sep : ∀ i j, i < j → j < N → 2*u j < u i) :
    4*(B*N^28) ≤ u (N-1-N/21) := by
  have lower (j : ℕ) (hj : j < N) : 2^j*B ≤ u (N-1-j) := by
    induction j with
    | zero => simp only [pow_zero,one_mul,Nat.sub_zero]; exact (lo _ (by omega)).le
    | succ j ih =>
      rw [pow_succ',mul_assoc]
      exact (Nat.mul_le_mul_left 2 (ih (by omega))).trans
        (sep _ (N-1-j) (by omega) (by omega)).le
  have e : 4*N^28 ≤ 2^(N/21) :=
    (Nat.mul_le_mul_left 4 (Nat.pow_le_pow_left (show N ≤ 21*(N/21+1) by omega) _)).trans
      (exp_bound _ (by omega))
  rw [show 4*(B*N^28)=4*N^28*B by ring]
  exact (Nat.mul_le_mul_right _ e).trans (lower _ (by omega))
end LastStrip

theorem not_condorcet_four_fold_gap_4998 : ¬ condorcet_four_local_gap 4998 := by
  rintro ⟨N,b,r,t,f,big,bp,top,order,loc,approx,gap⟩
  let M := N-1-N/21
  have large : 951/1000 ≤ (M:ℝ)*(1/(N:ℝ)) := by
    have e : 951*N ≤ 1000*M := by unfold M; omega
    rw [←mul_div_assoc,mul_one,div_le_div_iff₀ (by norm_num) (by exact_mod_cast (show 0 < N by omega)),mul_comm (M:ℝ)]
    exact_mod_cast e
  obtain ⟨lo,sep,Q,ne,cv,valid,act⟩ := condorcet_fold_strip_family big bp t top order f loc approx gap
  exact condorcet_finite_floor_profiles N M (9*b) _ Q big (by positivity) (by unfold M; omega) large
    (LastStrip.width big lo sep) sep ne cv valid act
