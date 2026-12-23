import AFTD.Prelude
import AFTD.Kb.GameTheoryEconomics.OrdinalEf1BatchRule
import AFTD.Kb.GameTheoryEconomics.OrdinalEf1PairLottery
import AFTD.Kb.GameTheoryEconomics.OrdinalEf1BatchNeighbors
import AFTD.Kb.GameTheoryEconomics.AllocationDist
import AFTD.Kb.GameTheoryEconomics.IsEqualMarginalLottery

/-!
# ordinal_ef1_batch_conflicts

Topic: fair_division   Node: 66dd7ec26c49

Provenance: helper lemma. OP-4259, IN-2620. The lottery variant proposed here uses the owner-change distance of arXiv:2612.18859 §2. Theorem 3 there studies repairs of deterministic allocations. Here both laws are prescribed and each pair of rankings can have its own coupling.

In any rule attaining bound r with budget h, take two neighboring rankings. The expected number of pairs of the second ranking whose goods have the same owner in the first lottery is at most r.
-/

open Finset
set_option maxHeartbeats 1300000

theorem ordinal_ef1_batch_conflicts {h m : ℕ} {r : ℝ}
    (μ : Equiv.Perm (Fin m) → (Fin m → Fin 2) → ℝ)
    (u : ordinal_ef1_batch_rule h r μ) (π σ : Equiv.Perm (Fin m))
    (near : ordinal_ef1_batch_neighbors h π σ) :
    let F := fun a : Fin m → Fin 2 =>
      Finset.univ.filter (fun i : Fin (m/2) =>
        a (σ ⟨2*i.val,by omega⟩) = a (σ ⟨2*i.val+1,by omega⟩))
    (∑ a, μ π a * ((F a).card : ℝ)) ≤ r := by
  intro F
  have count (a b : Fin m → Fin 2) (pb : 0 < μ σ b) : (F a).card ≤ allocation_dist a b := by
    let x := fun i : Fin (m/2) => σ ⟨2*i.val,by omega⟩
    let y := fun i : Fin (m/2) => σ ⟨2*i.val+1,by omega⟩
    let pick := fun i => if a (x i)=b (x i) then y i else x i
    unfold allocation_dist hammingDist
    apply card_le_card_of_injOn pick
    · intro i hi
      have e : a (x i) = a (y i) := (mem_filter.mp hi).2
      have f : b (x i) ≠ b (y i) := (u.1 σ).2.2 b pb i.val (by omega)
      refine mem_filter.mpr ⟨mem_univ _,?_⟩
      unfold pick
      split
      next z => exact fun w => f (z.symm.trans (e.trans w))
      next z => exact z
    · intro i _ j _ eq
      unfold pick x y at eq
      split_ifs at eq <;> have e := congrArg Fin.val (σ.injective eq) <;> simp only at e <;> omega
  obtain ⟨γ,pos,row,col,cost⟩ := u.2 π σ near
  refine le_trans (sum_le_sum ?_) cost
  intro a _
  rw [←row,sum_mul]
  refine sum_le_sum fun b _ => ?_
  rcases (pos a b).eq_or_lt with e|e
  · rw [←e,zero_mul,zero_mul]
  have p : 0 < μ σ b := by
    rw [←col]
    exact e.trans_le (single_le_sum (f:=fun v => γ v b) (fun v _ => pos v b) (mem_univ a))
  exact mul_le_mul_of_nonneg_left (by exact_mod_cast count a b p) e.le
