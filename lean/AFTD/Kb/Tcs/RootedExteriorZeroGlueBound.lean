import AFTD.Prelude
import AFTD.Kb.Tcs.RootedExteriorZeroBound
import AFTD.Kb.Tcs.CutAntipodalBlockPath
import AFTD.Kb.GameTheoryEconomics.TotalPreorder
import AFTD.Kb.GameTheoryEconomics.LinearOrderToTotalPreorder

/-!
# rooted_exterior_zero_glue_bound

Topic: graphs   Node: 3a208b76e94a

Provenance: helper lemma. Helper for OP-3620, the proposed weighted rooted chain minimum. Uses the rooted graphs and block operations developed for arXiv:2612.00029, Conjecture 1, and the terminal prefix work on OP-2743.

For integer signatures satisfying the zero-away bounds at orders a,b at least two, their glued signature satisfies the bound at n=a+b−1 provided its root product meets the required rooted lower bound.
-/

open CycleCut1491.Word in
theorem rooted_exterior_zero_glue_bound (a b n : ℕ) (N H M J : ℤ)
    (ha : 2 ≤ a) (hb : 2 ≤ b) (hn : n+1=a+b)
    (hA : rooted_exterior_zero_bound a N H) (hB : rooted_exterior_zero_bound b M J)
    (h0 : x n + 1 ≤ H*J) :
    rooted_exterior_zero_bound n (N+M-1+(H-1)*(J-1)) (H*J) := by
  wlog hab : a ≤ b generalizing a b N M H J
  · rw [add_comm N M,mul_comm (H-1),mul_comm H]
    exact this b a M J N H hb ha (by omega) hB hA (by rwa [mul_comm]) (by omega)
  have hx (k : ℕ) (hk : 2 ≤ k) : 2*x k = (k:ℤ)*(k-1) := by
    have h := Nat.div_two_mul_two_of_even (Nat.even_mul_pred_self k)
    have hh : ((k-1 : ℕ) : ℤ)=(k:ℤ)-1 := by omega
    unfold x
    rw [←hh]
    exact_mod_cast (show 2*(k*(k-1)/2)=k*(k-1) by omega)
  have small (k : ℕ) (A B : ℤ) (h : rooted_exterior_zero_bound k A B) :
      2*x k-1 ≤ A := by
    rcases h.2 with h|⟨rfl,h,_⟩|⟨rfl,h,_⟩
    · unfold CycleCut1491.Word.delta at h
      split at h <;> omega
    · rw [show x 4 = 6 by decide]; omega
    · rw [show x 5 = 10 by decide]; omega
  refine ⟨h0,?_⟩
  have lA := small a N H hA
  have lB := small b M J hB
  have rA := hA.1
  have rB := hB.1
  have pA : 1 ≤ x a := x_pos ⟨a,ha⟩
  have pB : 1 ≤ x b := x_pos ⟨b,hb⟩
  have low : x a*x b ≤ (H-1)*(J-1) :=
    mul_le_mul (by omega) (by omega) (by omega) (by omega)
  have d : 0 ≤ CycleCut1491.Word.delta n := by unfold CycleCut1491.Word.delta; split <;> decide
  have eq : 2*x n = 2*x a + 2*x b + 2*((a:ℤ)-1)*((b:ℤ)-1) := by
    rw [hx a ha,hx b hb,hx n (by omega),show (n:ℤ)=a+b-1 by omega]; ring
  by_cases hlarge : 3 ≤ a ∧ 4 ≤ b
  · left
    have ax : 3*((a:ℤ)-1) ≤ 2*x a := by
      rw [hx a ha]
      exact mul_le_mul_of_nonneg_right (by omega) (by omega)
    have bx : 2*((b:ℤ)-1) ≤ x b := by
      have hh : 4*((b:ℤ)-1) ≤ 2*x b := by
        rw [hx b hb]; exact mul_le_mul_of_nonneg_right (by omega) (by omega)
      omega
    have h1 := mul_le_mul ax bx (by omega) (by omega)
    have h2 : (2:ℤ)*3 ≤ ((a:ℤ)-1)*((b:ℤ)-1) :=
      mul_le_mul (by omega) (by omega) (by decide) (by omega)
    linarith only [h1,h2,d,eq,low,lA,lB]
  by_cases hbig : 5 ≤ b
  · left
    have ea : a = 2 := by omega
    subst a
    have h3 : (5:ℤ)*(b-1) ≤ 2*x b := by
      rw [hx b hb]; exact mul_le_mul_of_nonneg_right (by omega) (by omega)
    rw [show x 2 = 1 by decide] at low eq
    have hn3 : 3 ≤ N := by
      have h := hA.2
      norm_num [x,CycleCut1491.Word.delta] at h
      exact h
    have h4 : (5:ℤ) ≤ b := by omega
    norm_num at eq
    linarith only [h3,h4,d,eq,low,hn3,lB]
  have eA := hA.2
  have eB := hB.2
  have cases : (a=2 ∧ b=2 ∧ n=3) ∨ (a=2 ∧ b=3 ∧ n=4) ∨
      (a=2 ∧ b=4 ∧ n=5) ∨ (a=3 ∧ b=3 ∧ n=5) := by omega
  rcases cases with ⟨rfl,rfl,rfl⟩|⟨rfl,rfl,rfl⟩|⟨rfl,rfl,rfl⟩|⟨rfl,rfl,rfl⟩ <;>
    norm_num [x,CycleCut1491.Word.delta] at rA rB eA eB low ⊢
  · omega
  · have hp : (2:ℤ)*4 ≤ H*J := mul_le_mul rA rB (by decide) (by omega)
    omega
  · rcases eB with h|⟨h,hj⟩
    · omega
    · have hp : (2:ℤ)*8 ≤ H*J := mul_le_mul rA hj (by decide) (by omega)
      have hp' : (1:ℤ)*7 ≤ (H-1)*(J-1) :=
        mul_le_mul (by omega) (by omega) (by decide) (by omega)
      omega
  · have hp : (4:ℤ)*4 ≤ H*J := mul_le_mul rA rB (by decide) (by omega)
    omega
