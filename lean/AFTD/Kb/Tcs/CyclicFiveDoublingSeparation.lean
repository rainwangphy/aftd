import AFTD.Prelude
import AFTD.Kb.Tcs.CyclicFiveRootDifferenceSet

/-!
# cyclic_five_doubling_separation

Topic: combinatorics   Node: c5ab62bb673c

Provenance: helper lemma. Orbit argument for OP-3750, arXiv:2612.23273, Question 3. The polynomial test for small parameters is recorded in experiment #72103.

For q = 5^(3^n), a root u of X^(q+1)+X+1 in characteristic five cannot have u^d as another root for any even integer d with 0 < d < 3^(n+1).
-/

namespace CyclicPlaneFive
open Polynomial Function
variable {K : Type*} [Field K] [CharP K 5]

lemma noFixed {n q : ℕ} (hq : q = 5^(3^n)) {u : K} (h : u^(q+1)+u+1=0) :
    u^q ≠ u := by
  intro hu
  have hm : q % 3 = 2 := by
    rw [hq]
    clear h hu hq
    induction n with
    | zero => decide
    | succ n ih => rw [pow_succ 3,pow_mul,Nat.pow_mod _ 3 3,ih]
  rw [pow_succ,hu,← sq] at h
  have h3 : u^3=1 := by linear_combination (u-1)*h
  have e : u^2=u := by
    calc
      u^2 = u^(q%3+3*(q/3)) := by rw [pow_add,pow_mul,h3,one_pow,mul_one,hm]
      _ = u := by rw [Nat.mod_add_div,hu]
  have hne : (↑(3:ℕ) : K) ≠ 0 := by rw [Ne,CharP.cast_eq_zero_iff K 5]; decide
  apply hne
  norm_num
  linear_combination (2*u+1)*e - (2*u-3)*h

lemma orbit {n q : ℕ} (hq : q = 5^(3^n)) {u : K} (h : u^(q+1)+u+1=0) :
    Set.InjOn (fun i : ℕ => u^(5^i)) (Set.Iio (3^(n+1))) := by
  let f : K → K := fun x => x^5
  have it (i : ℕ) : f^[i] u = u^(5^i) := by
    induction i with
    | zero => simp
    | succ i ih => rw [iterate_succ_apply', ih, pow_succ 5, pow_mul]
  have per : IsPeriodicPt f (3^(n+1)) u := by
    change f^[3^(n+1)] u = u
    have pos : q ≠ 0 := by rw [hq]; positivity
    have eu := toUnity (q:=q) ⟨3^n,hq⟩ h
    have eq : q^3 = (q^2+q+1)*(q-1)+1 := by
      obtain ⟨k,rfl⟩ := Nat.exists_eq_succ_of_ne_zero pos
      rw [Nat.succ_sub_one,Nat.succ_eq_add_one]
      ring
    rw [it,pow_succ 3,pow_mul 5,← hq,eq,pow_succ,pow_mul,eu,one_pow,one_mul]
  have len : minimalPeriod f u = 3^(n+1) := by
    obtain ⟨k,hk,e⟩ := (Nat.dvd_prime_pow (by decide : Nat.Prime 3)).mp
      (isPeriodicPt_iff_minimalPeriod_dvd.mp per)
    by_cases hs : k ≤ n
    · have hp : IsPeriodicPt f (3^n) u :=
        isPeriodicPt_iff_minimalPeriod_dvd.mpr (e.symm ▸ pow_dvd_pow 3 hs)
      change f^[3^n] u = u at hp
      rw [it,←hq] at hp
      exact (noFixed hq h hp).elim
    · rw [e,show k=n+1 by omega]
  simpa only [len,it] using (iterate_injOn_Iio_minimalPeriod (f:=f) (x:=u))

end CyclicPlaneFive

open Polynomial

theorem cyclic_five_doubling_separation {K : Type*} [Field K] [CharP K 5]
    {n q d : ℕ} (hq : q=5^(3^n)) (hd : 0 < d) (he : Even d) (hlt : d < 3^(n+1))
    {u : K} (h : u^(q+1)+u+1=0) : (u^d)^(q+1)+u^d+1 ≠ 0 := by
  classical
  let _ : Fact (Nat.Prime 5) := ⟨by decide⟩
  intro overlap
  have hu : u^(q+1) = -(u+1) := by linear_combination h
  rw [← pow_mul,mul_comm d,pow_mul,hu,he.neg_pow] at overlap
  let G : K[X] := (X+1)^d + X^d + 1
  have nz : G ≠ 0 := by
    intro hz
    have e := congrArg (eval (0 : K)) hz
    have hne : (↑(2:ℕ) : K) ≠ 0 := by rw [Ne,CharP.cast_eq_zero_iff K 5]; decide
    apply hne
    simpa [G,zero_pow hd.ne',one_add_one_eq_two] using e
  have dg : G.natDegree ≤ d := by
    apply natDegree_add_le_of_degree_le _ (by simp)
    apply natDegree_add_le_of_degree_le _ (by simp)
    have dl : (X+(1:K[X])).natDegree ≤ 1 :=
      natDegree_add_le_of_degree_le (by simp) (by simp)
    rw [natDegree_pow]
    simpa [mul_comm] using Nat.mul_le_mul_left d dl
  let Z := (Finset.range (3^(n+1))).image (fun i : ℕ => u^(5^i))
  have cz : Z.card = 3^(n+1) := by
    unfold Z
    rw [Finset.card_image_of_injOn, Finset.card_range]
    simpa only [Finset.coe_range] using CyclicPlaneFive.orbit hq h
  have sub : Z.val ⊆ G.roots := by
    intro x hx
    obtain ⟨i,_,rfl⟩ := Finset.mem_image.mp (show x ∈ Z from hx)
    rw [mem_roots nz]
    have hi := congrArg (iterateFrobenius K 5 i) overlap
    simpa only [IsRoot,G,eval_add,eval_pow,eval_X,eval_one,map_add,map_pow,map_one,
      map_zero,iterateFrobenius_def] using hi
  exact hlt.not_ge (cz ▸ (card_le_degree_of_subset_roots sub).trans dg)
