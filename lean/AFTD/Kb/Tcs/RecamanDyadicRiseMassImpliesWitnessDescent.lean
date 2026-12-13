import AFTD.Prelude
import AFTD.Kb.Tcs.FiniteWalk
import AFTD.Kb.Tcs.FiniteWalkWitnessedUpSteps
import AFTD.Kb.Tcs.FiniteWalkDownSteps
import AFTD.Kb.Tcs.RecamanAscendingBridgeTestIffWitnessDescent
import AFTD.Kb.Tcs.FiniteWalkWitness

/-!
# recaman_dyadic_rise_mass_implies_witness_descent

Topic: combinatorics   Node: 3688ca149058

Provenance: helper lemma. OP-2872, arXiv:2612.03291, Conjecture 7.3. The dyadic rise-mass test was motivated by the maximum observed in experiment 60057 and by concatenations of the two sharp blocks.

On a nonnegative bridge from zero to its maximum H, give a rise from h weight 2^h, let M be the total weight, and let E count unwitnessed rises. If 60(1+M) ≤ 71·2^E on every such bridge, then the witness–descent inequality holds in every finite sign walk.
-/

theorem recaman_dyadic_rise_mass_implies_witness_descent
    (test : ∀ (H N : Nat) (u : Fin (N+1) → Int), finite_walk N u →
      u 0=0 → u (Fin.last N)=H → (∀ i,0≤u i ∧ u i≤H) →
      let U := Finset.univ.filter (fun t : Fin N => u t.succ = u t.castSucc+1)
      60*(1+∑ t ∈ U, (2:Nat)^(u t.castSucc).toNat) ≤
        71*2^(U.card-(finite_walk_witnessed_up_steps u).card)) :
    ∀ (N : Nat) (u : Fin (N+1) → Int), finite_walk N u →
      (finite_walk_witnessed_up_steps u).card ≤ (finite_walk_down_steps u).card := by
  classical
  apply recaman_ascending_bridge_test_iff_witness_descent.mpr
  intro H N u hu start finish bd
  let U:=Finset.univ.filter (fun t : Fin N => u t.succ=u t.castSucc+1)
  let D:=finite_walk_down_steps u
  let W:=finite_walk_witnessed_up_steps u
  let powH (i : Fin (N+1)) := (2:Nat)^(u i).toNat
  have rise (t : Fin N) :
      powH t.succ ≤ powH t.castSucc + if t∈U then powH t.castSucc else 0 := by
    have nn:=(bd t.castSucc).1
    rcases hu t with up|dn
    · have h : t∈U := Finset.mem_filter.mpr ⟨Finset.mem_univ t,up⟩
      rw [if_pos h]
      unfold powH
      rw [show (u t.succ).toNat=(u t.castSucc).toNat+1 by omega,pow_succ]
      omega
    · refine le_trans ?_ (Nat.le_add_right _ _)
      exact Nat.pow_le_pow_right (by decide) (show (u t.succ).toNat ≤ (u t.castSucc).toNat by omega)
  have mass : 2^H ≤ 1+∑ t ∈ U,powH t.castSucc := by
    have sum:=Finset.sum_le_sum (s:=Finset.univ) (fun t _ => rise t)
    rw [Finset.sum_add_distrib] at sum
    have z : (∑ t : Fin N,if t∈U then powH t.castSucc else 0) = ∑ t ∈ U,powH t.castSucc := by
      rw [← Finset.sum_filter]
      congr 1
      ext t
      simp
    rw [z] at sum
    have cancel:=(Fin.sum_univ_succ powH).symm.trans (Fin.sum_univ_castSucc powH)
    have s : powH 0=1 := by simp [powH,start]
    have f : powH (Fin.last N)=2^H := by simp [powH,finish]
    rw [s,f] at cancel
    omega
  have bal (t : Fin N) :
      u t.succ+(if t∈D then (1:Int) else 0)=u t.castSucc+(if t∈U then (1:Int) else 0) := by
    simp only [D,U,finite_walk_down_steps,Finset.mem_filter,Finset.mem_univ,true_and]
    rcases hu t with pos|neg <;> split_ifs <;> omega
  have flow:=congrArg (fun f : Fin N → Int => ∑ t, f t) (funext bal)
  rw [Finset.sum_add_distrib,Finset.sum_add_distrib] at flow
  have c := (Fin.sum_univ_succ u).symm.trans (Fin.sum_univ_castSucc u)
  rw [start,finish] at c
  have cnt (A : Finset (Fin N)) : (∑ t : Fin N, if t∈A then (1:Int) else 0)=(A.card:Int) := by simp
  rw [cnt,cnt] at flow
  have sub : W ⊆ U := fun t ht => Finset.mem_filter.mpr ⟨Finset.mem_univ t,(Finset.mem_filter.mp ht).2.1⟩
  have le:=Finset.card_le_card sub
  have upper : 60*(1+∑ t ∈ U,powH t.castSucc) ≤ 71*2^(U.card-W.card) :=
    test H N u hu start finish bd
  change W.card ≤ D.card
  by_contra! bad
  have force : (2:Nat)^(U.card-W.card+1) ≤ 2^H := Nat.pow_le_pow_right (by decide) (show U.card-W.card+1≤H by omega)
  rw [pow_succ] at force
  have pos : 0 < 2^(U.card-W.card) := by positivity
  omega
