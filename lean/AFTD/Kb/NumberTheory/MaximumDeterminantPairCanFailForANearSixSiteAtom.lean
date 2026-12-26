import AFTD.Prelude
import AFTD.Kb.NumberTheory.DavenportDet
import AFTD.Kb.NumberTheory.IntBoxTwo

/-!
# maximum_determinant_pair_can_fail_for_a_near_six_site_atom

Topic: elementary_number_theory   Node: 8547e4e78c01

Provenance: helper lemma. AFTD research on arXiv:2610.16562, Conjecture 1. Auxiliary result on the six-site signed length question. The maximum determinant test was investigated in experiments 79901 and 79932.

There are six pairwise distinct integer sites in the closed square of radius 29 and positive integer multiplicities summing to 3310, at least 4·29²−2·29. The weighted vector sum vanishes and the only integral zero relations between zero and these counts are zero and the full counts. Allowing unrestricted signed counts at sites 0 and 1 of determinant 1508 still leaves only these two relations. The determinant of sites 0 and 3 is 1624, and these are the only ordered indices of determinant at least 1624. Allowing signed counts at 0 and 3, while keeping all other counts in their intervals, permits an integral zero relation of signed length strictly between zero and 3310.
-/

set_option maxHeartbeats 1200000
set_option maxRecDepth 6000

theorem maximum_determinant_pair_can_fail_for_a_near_six_site_atom :
    ∃ (P : Fin 6 → ℤ×ℤ) (x : Fin 6 → ℤ),
      Function.Injective P ∧ (∀ i,P i ∈ int_box_two 29 ∧ 0 < x i) ∧
      (∑ i,x i*(P i).1)=0 ∧ (∑ i,x i*(P i).2)=0 ∧
      (∑ i,x i)=3310 ∧ 4*(29:ℤ)^2-2*29 ≤ ∑ i,x i ∧
      (∀ y : Fin 6 → ℤ, (∀ i,0 ≤ y i ∧ y i ≤ x i) →
        (∑ i,y i*(P i).1)=0 → (∑ i,y i*(P i).2)=0 → y=0 ∨ y=x) ∧
      davenport_det (P 0) (P 1)=1508 ∧
      (∀ y : Fin 6 → ℤ, (∀ i,i≠0 → i≠1 → 0 ≤ y i ∧ y i ≤ x i) →
        (∑ i,y i*(P i).1)=0 → (∑ i,y i*(P i).2)=0 → y=0 ∨ y=x) ∧
      davenport_det (P 0) (P 3)=1624 ∧
      (∀ a b,davenport_det (P a) (P b) ≥ 1624 → a=0 ∧ b=3) ∧
      ∃ y : Fin 6 → ℤ, (∀ i,i≠0 → i≠3 → 0 ≤ y i ∧ y i ≤ x i) ∧
        (∑ i,y i*(P i).1)=0 ∧ (∑ i,y i*(P i).2)=0 ∧
        0 < (∑ i,y i) ∧ (∑ i,y i) < ∑ i,x i := by
  let P : Fin 6 → ℤ×ℤ := ![(29,29),(-29,23),(22,-29),(-28,28),(-7,-6),(22,23)]
  let x : Fin 6 → ℤ := ![333,1472,1502,1,1,1]
  have strong : ∀ y : Fin 6 → ℤ, (∀ i,i≠0 → i≠1 → 0 ≤ y i ∧ y i ≤ x i) →
        (∑ i,y i*(P i).1)=0 → (∑ i,y i*(P i).2)=0 → y=0 ∨ y=x := by
    intro y h hx hy
    have h2 : 0 ≤ y 2 ∧ y 2 ≤ 1502 := h 2 (by decide) (by decide)
    have h3 : 0 ≤ y 3 ∧ y 3 ≤ 1 := h 3 (by decide) (by decide)
    have h4 : 0 ≤ y 4 ∧ y 4 ≤ 1 := h 4 (by decide) (by decide)
    have h5 : 0 ≤ y 5 ∧ y 5 ≤ 1 := h 5 (by decide) (by decide)
    norm_num [Fin.sum_univ_succ,P] at hx hy
    simp only [show (2:Fin 5).succ=(3:Fin 6) by decide,
      show (2:Fin 4).succ.succ=(4:Fin 6) by decide,
      show (2:Fin 3).succ.succ.succ=(5:Fin 6) by decide] at hx hy
    let t := -9*y 0+2*y 2-y 3+2*y 4-7*y 5
    have sc : y 2 + 4*y 3 + y 4 + y 5 = 1508*t := by
      dsimp [t]
      linear_combination 207*hx + 261*hy
    have one : t=0 ∨ t=1 := by omega
    have va : 29*52*y 0 + (23*22+29*(-29))*y 2 + (23*(-28)+29*28)*y 3 +
        (23*(-7)+29*(-6))*y 4 + (23*22+29*23)*y 5 = 0 := by
      linear_combination 23*hx + 29*hy
    rcases one with ht|ht
    · left
      have done : y 0=0 ∧ y 1=0 ∧ y 2=0 ∧ y 3=0 ∧ y 4=0 ∧ y 5=0 := by omega
      funext i
      fin_cases i <;> simp [done]
    · right
      have done : y 0=333 ∧ y 1=1472 ∧ y 2=1502 ∧ y 3=1 ∧ y 4=1 ∧ y 5=1 := by omega
      funext i
      fin_cases i <;> simp [done,x]
  refine ⟨P,x,?_,?_,?_,?_,?_,?_,fun y h => strong y (fun i _ _ => h i),?_,strong,?_,?_,
    ![156,0,1299,1183,0,1],?_⟩
  all_goals clear strong
  · change ∀ ⦃i j : Fin 6⦄,P i=P j → i=j
    decide +revert
  all_goals decide +revert
