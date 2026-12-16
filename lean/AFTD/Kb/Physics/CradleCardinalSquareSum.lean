import AFTD.Prelude
import AFTD.Kb.Physics.CradleTrigonometricCardinalDecay
import AFTD.Kb.GameTheoryEconomics.LinearOrderToTotalPreorder
import AFTD.Kb.GameTheoryEconomics.TotalPreorder

/-!
# cradle_cardinal_square_sum

Topic: classical_mechanics   Node: 64a4f90fc280

Provenance: helper lemma. OP-3551, uniform component contrast for the inverse construction of arXiv:2008.01685, Sections III–V. Induct on M with stronger bound (5−4/√(M+1))e². For index ±(M+1) bound the square by e²/(M+2)^(3/2) and use 1/(M+2)^(3/2) ≤ 2(1/√(M+1)−1/√(M+2)) by rationalizing.

For real coefficients c on the integers from −M to M satisfying (1+|j|)³ cⱼ⁴≤e⁴, their sum of squares is at most 5e².
-/

open Finset
set_option maxHeartbeats 2300000
namespace CradleL2
open Real

lemma step {x u e : ℝ} (px : 0 < x) (h : (x+1)^3*u^4 ≤ e^4) :
    u^2 ≤ 2*e^2*(1/√x-1/√(x+1)) := by
  let a := √x
  let b := √(x+1)
  have pa : 0 < a := by unfold a;positivity
  have pb : 0 < b := by unfold b;positivity
  have ab : a ≤ b := Real.sqrt_le_sqrt (by linarith)
  have aa : a^2=x := Real.sq_sqrt px.le
  have bb : b^2=x+1 := Real.sq_sqrt (by positivity)
  have m : b^3*u^2 ≤ e^2 := by
    apply le_of_sq_le_sq _ (sq_nonneg _)
    rw [mul_pow,←pow_mul,mul_comm 3 2,pow_mul,bb,←pow_mul,←pow_mul e]
    exact h
  have v : (b-a)*(a+b)=1 := by linarith only [aa,bb]
  have bound : 1/b^3 ≤ 2*(1/a-1/b) := by
    field_simp
    apply le_of_mul_le_mul_right _ (by positivity : 0 < a+b)
    nlinarith only [mul_le_mul_of_nonneg_right ab pb.le,
      pow_le_pow_left₀ pa.le ab 2,
      congrArg (fun y : ℝ => b^2*y) v]
  apply le_trans _ (show e^2*(1/b^3) ≤ _ by
    rw [mul_comm 2 (e^2),mul_assoc]
    exact mul_le_mul_of_nonneg_left bound (sq_nonneg _))
  rw [←mul_div_assoc,mul_one,le_div_iff₀ (by positivity),mul_comm]
  exact m

end CradleL2

theorem cradle_cardinal_square_sum {M : ℕ} {e : ℝ} (c : ℤ → ℝ)
    (hc : ∀ j ∈ Finset.Icc (-(M:ℤ)) (M:ℤ), (1+|(j:ℝ)|)^3*(c j)^4 ≤ e^4) :
    (∑ j ∈ Finset.Icc (-(M:ℤ)) (M:ℤ), (c j)^2) ≤ 5*e^2 := by
  let J := fun n : ℕ => Icc (-(n:ℤ)) (n:ℤ)
  suffices h : (∑ j ∈ J M, (c j)^2) ≤ 5*e^2-4*e^2*(1/Real.sqrt ((M:ℝ)+1)) from
    h.trans (sub_le_self _ (by positivity))
  induction M with
  | zero =>
    have h := hc 0 (by simp)
    norm_num at h
    have l : c 0 ^ 2 ≤ e^2 := by
      apply le_of_sq_le_sq _ (sq_nonneg _)
      rw [←pow_mul,←pow_mul]
      exact h
    norm_num [J]
    linarith
  | succ n ih =>
    have he : J (n+1) = insert ((n:ℤ)+1) (insert (-((n:ℤ)+1)) (J n)) := by
      ext m
      simp only [J,mem_Icc,mem_insert,Nat.cast_add,Nat.cast_one]
      omega
    change ∀ j ∈ J (n+1), _ at hc
    have hs : J n ⊆ J (n+1) := by rw [he];exact fun i hi => mem_insert_of_mem (mem_insert_of_mem hi)
    specialize ih (fun m hm => hc m (hs hm))
    have hp := hc ((n:ℤ)+1) (by rw [he];simp)
    have hn := hc (-((n:ℤ)+1)) (by rw [he];simp)
    push_cast at hp hn
    rw [abs_neg,abs_of_pos (by positivity : 0 < (n:ℝ)+1),add_comm 1] at hn
    rw [abs_of_pos (by positivity : 0 < (n:ℝ)+1),add_comm 1] at hp
    have ap := CradleL2.step (by positivity : 0 < (n:ℝ)+1) hp
    have an := CradleL2.step (by positivity : 0 < (n:ℝ)+1) hn
    rw [he,sum_insert (by simp only [mem_insert,J,mem_Icc];omega),
      sum_insert (by simp only [J,mem_Icc];omega)]
    push_cast
    linarith
