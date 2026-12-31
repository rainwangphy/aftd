import AFTD.Prelude
import AFTD.Kb.GameTheoryEconomics.EjrPrepaidAdaptive
import AFTD.Kb.GameTheoryEconomics.EjrBatchPeak
import AFTD.Kb.GameTheoryEconomics.EjrThreePurchaseLists
import AFTD.Kb.GameTheoryEconomics.TotalPreorder
import AFTD.Kb.GameTheoryEconomics.LinearOrderToTotalPreorder

/-!
# ejr_arms_core

Topic: social_choice   Node: f7096ad78592

Provenance: helper lemma. OP-22, IN-3649. Approval rankings, arXiv:2007.01795 Section 7.1 Question 2. Compare arXiv:2302.01989 Propositions 7–8 and arXiv:2612.35194 pages 2–3. With no witness, the fee condition bounds the missing price from C by tL. Sum the upper endpoint. When C has a witness its uniform count suffices by the absolute balance cap.

Take n=3t² and a=3. In a prepaid scheme of scale L suppose a demand is C union Z with C of size t² and Z of size t. Suppose originally every voter in C has v hits and no voter in Z exceeds t. The sum of balances on C plus Ltv is at most L(t(t+1)+t²v).
-/

namespace EJRArms
open Finset EJRBatch EJRThree EJRPrepaid
set_option maxHeartbeats 1800000
variable {n t : ℕ}

variable {S D C Z : Finset (Fin n)} {F P : Finset (Finset (Fin n))}
variable {M : Blocks n} {c r : Fin n → ℕ} {L : ℕ}

lemma max_sum (s : scheme S D F P 3 t L M c r)
    {A : Finset (Fin n)} (sub : A ⊆ S) : ∑ i ∈ A, r i ≤ A.card * (L*(1+t)) := by
  rw [←smul_eq_mul,←sum_const]
  apply sum_le_sum
  intro i h
  have e := (s.2.2.2.2.2.1 i (sub h)).2.2
  omega

lemma dual_local (s : scheme S D F P 3 t L M c r) {v : ℕ} {i : Fin n}
    (si : i ∈ S) (hi : initial D M i=v) :
    r i + c i*(t+1-v) ≤ L*(1+t) := by
  obtain ⟨price,_,e⟩ := s.2.2.2.2.2.1 i si
  rw [hi] at e
  let u := jr (rest S D P) i
  change r i + c i * (t+1-v-u) + L*u ≤ L*(1+t) at e
  linarith only [e,Nat.mul_le_mul_right u price,
    Nat.mul_le_mul_left (c i) (show t+1-v ≤ t+1-v-u+u by omega)]

end EJRArms
open EJRArms Finset EJRBatch EJRThree EJRPrepaid
set_option maxHeartbeats 1800000

theorem ejr_arms_core {n t L v : ℕ} {S D C Z : Finset (Fin n)}
    {F P : Finset (Finset (Fin n))} {M : Blocks n} {c r : Fin n → ℕ}
    (eq : n=3*(t*t)) (s : scheme S D F P 3 t L M c r)
    (g : C ∪ Z ∈ F) (cs : C ⊆ S) (zs : Z ⊆ S)
    (qc : C.card=t*t) (zc : Z.card=t)
    (uni : ∀ i ∈ C, initial D M i=v) (low : ∀ i ∈ Z, initial D M i≤t) :
    (∑ i ∈ C, r i) + L*t*v ≤ L*(t*(t+1)+t*t*v) := by
  by_cases hi : v≤t
  · have fee := s.2.2.2.2.2.2.2 _ g (by
      intro i m
      rcases mem_union.mp m with u|u
      · rw [uni i u]; exact hi
      exact low i u)
    have b : ∑ i ∈ Z, c i ≤ Z.card * L := by
      rw [←smul_eq_mul,←sum_const]
      exact sum_le_sum fun i m => (s.2.2.2.2.2.1 i (zs m)).1
    have u : ∑ i ∈ C ∪ Z, c i ≤ (∑ i ∈ C, c i) + ∑ i ∈ Z, c i := by
      have h : (∑ i ∈ C ∪ Z, c i) + (∑ i ∈ C ∩ Z, c i) =
          (∑ i ∈ C, c i) + ∑ i ∈ Z, c i := sum_union_inter
      omega
    rw [zc] at b
    have r0 : L*(t*t) ≤ (∑ i ∈ C,c i) + L*t := by linarith only [fee,b,u,congrArg (fun j => L*j) eq]
    have w := sum_le_sum (s:=C) fun i m => dual_local s (cs m) (uni i m)
    rw [sum_add_distrib,←sum_mul,sum_const,smul_eq_mul,qc] at w
    have x := Nat.sub_add_cancel (show v≤t+1 by omega)
    linarith only [w,Nat.mul_le_mul_right (t+1-v) r0,
      congrArg (fun j => L*t*t*j) x,congrArg (fun j => L*t*j) x]
  have h : t+1 ≤ v := by omega
  have le := max_sum s cs
  rw [qc] at le
  have base : L*t ≤ L*t*t := by
    have ht : t=0 ∨ 1≤t := by omega
    rcases ht with u|u
    · simp [u]
    simpa using Nat.mul_le_mul_left (L*t) u
  linarith only [le,Nat.mul_le_mul_right (v-(t+1)) base,
    congrArg (fun j => L*t*j) (Nat.sub_add_cancel h),
    congrArg (fun j => L*t*t*j) (Nat.sub_add_cancel h)]
