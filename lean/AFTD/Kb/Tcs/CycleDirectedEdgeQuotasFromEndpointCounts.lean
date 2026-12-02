import AFTD.Prelude
import AFTD.Kb.Tcs.SupertokenCycleClockwiseCompletionWithParkedLabels

/-!
# cycle_directed_edge_quotas_from_endpoint_counts

Topic: graphs   Node: ab44d38d80c2

Provenance: helper lemma. Routing step in the one-vacancy branch of Conjecture 4.5, arXiv:2611.06275 (OP-1169).

Consider labels in any chosen set on a finite directed cycle, each prescribed fewer than a full turn. A schedule moving one selected label clockwise at a time that matches the final site counts of these labels and their total prescribed number of steps also matches their prescribed traffic across every directed edge. Other labels can move independently.
-/

open Finset Fin.CommRing
namespace CycleQuotaFromTotals
variable {n k : ℕ} [NeZero n]

private theorem jump (v u : Fin n) (L : ℕ) (small : L<n) :
    (v-(u+(L:Fin n))).val+L=(v-u).val+(if (v-u).val<L then n else 0) := by
  rw [show v-(u+(L:Fin n))=(v-u)-(L:Fin n) by abel]
  have e := Fin.intCast_val_sub_eq_sub_add_ite (v-u) (L:Fin n)
  have cast : (L:Fin n).val=L := by simpa only [Fin.val_natCast] using Nat.mod_eq_of_lt small
  by_cases h : (v-u).val<L
  · have lt : ¬(L:Fin n)≤v-u := by simpa only [Fin.le_iff_val_le_val,cast,not_le] using h
    simp only [cast,lt,if_false] at e
    simp only [h,if_true]; omega
  · have le : (L:Fin n)≤v-u := by simpa only [Fin.le_iff_val_le_val,cast] using Nat.le_of_not_gt h
    simp only [cast,le,if_true] at e
    simp only [h,if_false]; omega

private theorem occupied_weight (A : Finset (Fin k)) (z : Fin k→Fin n) (v : Fin n) :
    (∑i ∈ A,(v-z i).val) = ∑w : Fin n,(A.filter fun i => z i=w).card*(v-w).val := by
  classical
  simp only [card_filter,sum_mul,ite_mul,one_mul,zero_mul]
  rw [sum_comm]
  apply sum_congr rfl
  intro i _
  simp

end CycleQuotaFromTotals

theorem cycle_directed_edge_quotas_from_endpoint_counts {n k : ℕ} [NeZero n] (hn : 2 ≤ n)
    (A : Finset (Fin k)) (c : ℕ→Fin k→Fin n) (a : ℕ→Fin k) (N : ℕ)
    (y : Fin k→Fin n) (L : Fin k→ℕ) (small : ∀ i ∈ A,L i<n)
    (goal : ∀ i ∈ A,y i=c 0 i+(L i:Fin n))
    (move : ∀ t, t<N → ∀ i ∈ A,c (t+1) i=if i=a t then c t i+1 else c t i)
    (finish : ∀ w : Fin n,(A.filter fun i => c N i=w).card=(A.filter fun i => y i=w).card)
    (total : (∑t ∈ range N,if a t∈A then 1 else 0)=∑i ∈ A,L i) :
    ∀ v : Fin n,(∑ t ∈ range N,if a t∈A ∧ c t (a t)=v then 1 else 0) =
        ∑ i ∈ A,if (v-c 0 i).val<L i then 1 else 0 := by
  classical
  intro v
  let weight (z : Fin k→Fin n) := ∑i ∈ A,(v-z i).val
  let work (t : ℕ) := if a t∈A then 1 else 0
  let hit (t : ℕ) := if a t∈A ∧ c t (a t)=v then 1 else 0
  have evol (t : ℕ) (ht : t<N) : weight (c (t+1))+work t=weight (c t)+n*hit t := by
    have e : (∑i ∈ A,((v-c (t+1) i).val+(if i=a t then 1 else 0))) =
        ∑i ∈ A, ((v-c t i).val+n*(if i=a t then (if c t (a t)=v then 1 else 0) else 0)) := by
      apply sum_congr rfl
      intro i hi
      rw [move t ht i hi]
      by_cases same : i=a t
      · subst i
        have h : (v-c t (a t)).val<1 ↔ c t (a t)=v := by
          constructor
          · intro lt
            apply Eq.symm
            apply sub_eq_zero.mp
            apply Fin.ext
            change (v-c t (a t)).val=0
            omega
          · rintro h
            simp [h]
        have j := CycleQuotaFromTotals.jump v (c t (a t)) 1 (by omega)
        by_cases atV : c t (a t)=v
        · simpa [atV] using j
        · simpa [atV,h] using j
      · simp [same]
    simp only [sum_add_distrib,←mul_sum] at e
    by_cases ha : a t∈A <;> by_cases hv : c t (a t)=v <;>
      simpa [weight,work,hit,ha,hv] using e
  have ledger (t : ℕ) (ht : t≤N) :
      weight (c t)+(∑j ∈ range t,work j)=weight (c 0)+n*(∑ j ∈ range t,hit j) := by
    induction t with
    | zero => simp
    | succ t ih =>
      have before := ih (by omega)
      have step := evol t (by omega)
      simp only [sum_range_succ,Nat.mul_add]
      omega
  have expected : weight y + (∑i ∈ A,L i) = weight (c 0)+n*(∑i ∈ A,if (v-c 0 i).val<L i then 1 else 0) := by
    dsimp only [weight]
    rw [←sum_add_distrib,mul_sum,←sum_add_distrib]
    apply sum_congr rfl
    intro i hi
    rw [goal i hi]
    have j := CycleQuotaFromTotals.jump v (c 0 i) (L i) (small i hi)
    split_ifs at j ⊢ <;> simp_all
  have fin : weight (c N)=weight y := by
    dsimp [weight]
    rw [CycleQuotaFromTotals.occupied_weight,CycleQuotaFromTotals.occupied_weight]
    simp only [finish]
  have e := ledger N le_rfl
  change (∑t ∈ range N,work t)=_ at total
  rw [fin,total,expected] at e
  have z := Nat.add_left_cancel e
  exact (Nat.eq_of_mul_eq_mul_left (by omega : 0<n) z).symm
