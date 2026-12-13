import AFTD.Prelude
import AFTD.Kb.NumberTheory.IntBoxTwo
import AFTD.Kb.GameTheoryEconomics.LinearOrderToTotalPreorder
import AFTD.Kb.GameTheoryEconomics.TotalPreorder

/-!
# six_site_square_atoms_can_exceed_the_unrestricted_three_site_penalty

Topic: elementary_number_theory   Node: ac9431464142

Provenance: helper lemma. OP-197, arXiv:2610.16562, Theorem 1 and Conjecture 1. Concentration of minimal zero-sum sequences in the planar square.

For every natural k ≥ 3 let m=2k+1. There exist six distinct lattice sites P₀ through P₅ in the closed square [−m,m]² with strictly positive integer multiplicities nᵢ. Both coordinate sums vanish and the only integer subcounts between zero and n with zero coordinate sums are zero and n. The multiplicities at indices four and five equal one. The other four satisfy n₀=n₂ ≤ n₁=n₃. The total L is 4m²−4m−2. Adding the three smallest counts n₀+n₄+n₅ to L gives strictly more than 4m².
-/

open scoped BigOperators
set_option maxRecDepth 14000
set_option maxHeartbeats 2000000

private theorem off_three_cert (t : ℤ) (v : Fin 6 → ℤ)
    (sx : v 0*(-(2*t+1))+v 1*(-2*t)+v 2*(2*t)+v 3*(2*t+1)+v 4*(-2*t)+v 5*0=0)
    (sy : v 0*(2*t+1)+v 1*(-2*t)+v 2*(2*t+1)+v 3*(-2*t)+v 4*(1-2*t)+v 5*1=0) :
    v 0+v 1+v 2+v 3+3*v 4+2*v 5=(4*t+1)^2*(v 0+v 1-v 2-v 3+v 4) := by
  linear_combination 2*(4*t+1)*sx+2*sy

theorem six_site_square_atoms_can_exceed_the_unrestricted_three_site_penalty
    (k : ℕ) (hk : 3≤k) :
    ∃ (P : Fin 6 → ℤ×ℤ) (n : Fin 6 → ℤ), Function.Injective P ∧
      (∀ i,P i∈int_box_two (2*k+1) ∧ 0<n i) ∧
      n 4=1 ∧ n 5=1 ∧ n 0=n 2 ∧ n 1=n 3 ∧ n 0≤n 1 ∧
      (∑ i,n i)=4*(2*(k:ℤ)+1)^2-4*(2*k+1)-2 ∧
      4*(2*(k:ℤ)+1)^2 < (∑ i,n i)+n 0+n 4+n 5 ∧
      (∑ i,n i*(P i).1)=0 ∧ (∑ i,n i*(P i).2)=0 ∧
      (∀ v : Fin 6 → ℤ,(∀ i,0≤v i ∧ v i≤n i) → (∑ i,v i*(P i).1)=0 →
        (∑ i,v i*(P i).2)=0 → v=0 ∨ v=n) := by
  let t : ℤ:=k
  have ht : 3≤t:=by dsimp [t];exact_mod_cast hk
  let a:=4*t^2+t-1
  let b:=4*t^2+3*t-1
  let P : Fin 6 → ℤ×ℤ := ![(-(2*t+1),2*t+1),(-2*t,-2*t),(2*t,2*t+1),
    (2*t+1,-2*t),(-2*t,1-2*t),(0,1)]
  let n : Fin 6 → ℤ := ![a,b,a,b,1,1]
  have ap : 0<a:=by dsimp [a];nlinarith
  have ab : a≤b:=by dsimp [a,b];omega
  have fact : 4*(2*t+1)^2<4*(2*t+1)^2-4*(2*t+1)-2+a+1+1:=by dsimp [a];nlinarith
  refine ⟨P,n,?_,?_,rfl,rfl,rfl,rfl,ab,?_,?_,?_,?_,?_⟩
  · intro i j e
    fin_cases i <;> fin_cases j <;> simp [P,Prod.ext_iff] at e ⊢ <;> omega
  · intro i
    fin_cases i <;> simp [P,n,int_box_two,Finset.mem_Icc]
    all_goals repeat' apply And.intro
    all_goals dsimp [t] at * <;> omega
  · change (∑ i,n i)=4*(2*t+1)^2-4*(2*t+1)-2
    simp [n,a,b,Fin.sum_univ_succ];ring
  · change 4*(2*t+1)^2 < (∑ i,n i)+a+1+1
    simp [n,a,b,Fin.sum_univ_succ]
    dsimp [a] at fact;linarith only [fact]
  · simp [P,n,a,b,Fin.sum_univ_succ];ring
  · simp [P,n,a,b,Fin.sum_univ_succ];ring
  intro v bound sx sy
  have eq:=off_three_cert t v
    (by simp [P,Fin.sum_univ_succ] at sx;linarith only [sx])
    (by simp [P,Fin.sum_univ_succ] at sy;linarith only [sy])
  have c0 : 0≤v 0 ∧ v 0≤a:=bound 0
  have c1 : 0≤v 1 ∧ v 1≤b:=bound 1
  have c2 : 0≤v 2 ∧ v 2≤a:=bound 2
  have c3 : 0≤v 3 ∧ v 3≤b:=bound 3
  have c4 : 0≤v 4 ∧ v 4≤1:=bound 4
  have c5 : 0≤v 5 ∧ v 5≤1:=bound 5
  have q : (4*t+1)^2=a+b+a+b+3*1+2*1:=by dsimp [a,b];ring
  have pos:=sq_nonneg (4*t+1)
  by_cases e : v 0+v 1-v 2-v 3+v 4≤0
  · have z:=mul_nonpos_of_nonneg_of_nonpos pos e
    left;funext i;fin_cases i <;> simp <;> omega
  · have z:=le_mul_of_one_le_right pos (show 1≤v 0+v 1-v 2-v 3+v 4 by omega)
    right;funext i;fin_cases i <;> simp [n] <;> omega
