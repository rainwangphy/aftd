import AFTD.Prelude
import AFTD.Kb.Physics.SpringChainFactorBound
import AFTD.Kb.Physics.SymmetricSpringChainFirstGapInstability
import AFTD.Kb.GameTheoryEconomics.TotalPreorder
import AFTD.Kb.GameTheoryEconomics.LinearOrderToTotalPreorder
import AFTD.Kb.Tcs.G

/-!
# spring_chain_remote_prod_bound

Topic: classical_mechanics   Node: 54628ef70ed5

Provenance: helper lemma. step towards spring_chain_remote_weight_ratio

The product over CradleCuts.other j of (v_l²/u_l²)((u_l²−u_j²)/(v_l²−u_j²)) deviates from 1 by at most R(u_j/(Bn))² with R depending only on B.
-/

open Finset
namespace RemoteFactor
lemma shift {X : Type} (s : Finset X) (f : X → ℝ) :
    |(∏ i ∈ s,f i)-1| + 1 ≤ Real.exp (∑ i ∈ s,|f i-1|) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | @insert a s e ih =>
    rw [prod_insert e,sum_insert e,Real.exp_add]
    let y := ∏ i ∈ s,f i
    have py : |y| ≤ |y-1|+1 := by simpa using abs_add_le (y-1) 1
    calc
      _ = |(f a-1)*y+(y-1)|+1 := by change |f a*y-1|+1=_;ring_nf
      _ ≤ |f a-1| *(|y-1|+1)+|y-1|+1 := by
        refine add_le_add_left ((abs_add_le _ _).trans ?_) _
        rw [abs_mul];gcongr
      _ = (|f a-1|+1)*(|y-1|+1) := by ring
      _ ≤ _ := mul_le_mul (Real.add_one_le_exp _) ih (by positivity) (by positivity)

lemma prod_abs {X : Type} (s : Finset X) (f : X → ℝ) {D : ℝ}
    (h : ∑ i ∈ s, |f i-1| ≤ D) : |(∏ i ∈ s,f i)-1| ≤ D * Real.exp D := by
  have g := (shift s f).trans (Real.exp_le_exp.mpr h)
  have a := mul_le_mul_of_nonneg_right (Real.add_one_le_exp (-D)) (Real.exp_pos D).le
  rw [←Real.exp_add,neg_add_cancel,Real.exp_zero] at a
  linarith
end RemoteFactor
set_option maxHeartbeats 1000000

/-- Perturbation bound on the product of remote weight ratio factors. -/
theorem spring_chain_remote_prod_bound (B : ℝ) (pb : 1 ≤ B) :
    ∃ R : ℝ, 1 ≤ R ∧ ∀ {n : ℕ}, 1 ≤ n →
    ∀ {u v : Fin (n+1) → ℝ},
    u 0 = 0 → v 0 = 0 →
    (∀ i j : Fin (n+1), i ≤ j → ((j.val:ℝ)-i.val)/100 ≤ u j - u i) →
    (∀ i j : Fin (n+1), i ≤ j → ((j.val:ℝ)-i.val)/100 ≤ v j - v i) →
    (∀ j, |v j - u j| ≤ 4) →
    (∀ i, u i ≤ B * n) → (∀ i, v i ≤ B * n) →
    (∀ i, u i ≠ v i → (n:ℝ)/B ≤ u i ∧ (n:ℝ)/B ≤ v i) →
    ∀ j, j ≠ 0 → u j ≤ (n:ℝ)/(2*B) →
      (B * n)^2 * |(∏ l ∈ CradleCuts.other j, (v l^2 / u l^2) * ((u l^2 - u j^2) / (v l^2 - u j^2))) - 1| ≤
        R * u j^2 := by
  have bp : 0<B := by linarith
  refine ⟨1+200*B^7*Real.exp (200*B^7),by exact le_add_of_nonneg_right (by positivity),?_⟩
  intro n pn u v u0 v0 su sv short top top' far j hj low
  have np : 0<(n:ℝ) := by exact_mod_cast (show 0<n by omega)
  have mu : StrictMono u := by
    intro a b h
    have : (a.val:ℝ)<b.val := by exact_mod_cast h
    linarith [su a b h.le]
  have pos (a) : 0 ≤ u a := u0 ▸ mu.monotone (Fin.zero_le a)
  let f (l : Fin (n+1)) := (v l^2 / u l^2) * ((u l^2 - u j^2) / (v l^2 - u j^2))
  have h (l) (m : l ∈ CradleCuts.other j) :
      |f l-1| ≤ 200*B^5*u j^2/(n:ℝ)^3 := by
    by_cases eq : u l=v l
    · have ne := (mem_erase.mp m).1
      have z := (mem_erase.mp (mem_erase.mp m).2).1
      have lp : 0<u l := by rw [←u0];exact mu (lt_of_le_of_ne (Fin.zero_le _) z.symm)
      have x : u l^2-u j^2≠0 := by
        rw [sq_sub_sq]
        exact mul_ne_zero (by linarith [pos j]) (sub_ne_zero.mpr (mu.injective.ne ne))
      unfold f
      rw [←eq,div_self (ne_of_gt (by positivity : 0<u l^2)),div_self x,one_mul,sub_self,abs_zero]
      positivity
    exact spring_chain_factor_bound B pb pn (pos j) low (far l eq).1 (far l eq).2
      (top l) (top' l) (short l)
  have cc : ((CradleCuts.other j).card:ℝ) ≤ n := by
    exact_mod_cast (show (CradleCuts.other j).card ≤ n by
      unfold CradleCuts.other
      refine (card_le_card (erase_subset _ _)).trans ?_
      rw [card_erase_of_mem (mem_univ _),card_univ,Fintype.card_fin];omega)
  let D := 200*B^5*u j^2/(n:ℝ)^2
  have hs : ∑ l ∈ CradleCuts.other j, |f l-1| ≤ D := by
    refine (sum_le_sum h).trans ?_
    rw [sum_const,nsmul_eq_mul]
    calc
      _ ≤ (n:ℝ)*(200*B^5*u j^2/(n:ℝ)^3) := by gcongr
      _ = D := by unfold D;field_simp
  have bd : D≤200*B^7 := by
    have a : u j^2≤(B*n)^2 := by have := pos j;gcongr;exact top j
    unfold D
    rw [div_le_iff₀ (by positivity)]
    convert mul_le_mul_of_nonneg_left a (by positivity : 0≤200*B^5) using 1
    ring
  calc
    _ ≤ (B*n)^2 * (D*Real.exp (200*B^7)) :=
      mul_le_mul_of_nonneg_left ((RemoteFactor.prod_abs _ _ hs).trans
        (mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr bd) (by unfold D;positivity))) (sq_nonneg _)
    _ = (200*B^7*Real.exp (200*B^7))*u j^2 := by unfold D;field_simp <;> ring
    _ ≤ _ := mul_le_mul_of_nonneg_right (le_add_of_nonneg_left zero_le_one) (sq_nonneg _)
