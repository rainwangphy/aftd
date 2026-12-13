import AFTD.Prelude
import AFTD.Kb.Tcs.RecamanWitnessLayerNegativeVariation
import AFTD.Kb.Tcs.FiniteWalk
import AFTD.Kb.Tcs.FiniteWalkWitnessedUpSteps
import AFTD.Kb.Tcs.RecamanLevelArea
import AFTD.Kb.Tcs.FiniteWalkWitness
import AFTD.Kb.Tcs.RecamanFloorAreaCharge
import AFTD.Kb.GameTheoryEconomics.TotalPreorder
import AFTD.Kb.GameTheoryEconomics.LinearOrderToTotalPreorder
import AFTD.Kb.Tcs.Wt

/-!
# recaman_witness_layer_tripled_variation

Topic: combinatorics   Node: c02aa7cbceb4

Provenance: original. Related work: OP-2872, arXiv:2612.03291v1 §7. AFTD level-area negative-variation bound.

At any source height r of a finite sign walk, let W count witnessed rises departing r+1, let D count descents departing r+1, and let V sum max(r−u(t),0) over all steps. Then 3W≤V+2D+2.
-/

namespace RecamanTripleVariation

def debt {N : Nat} (u : Fin (N+1) → Int) (r : Int) (i : Fin (N+1)) : Nat :=
  Fin.induction (motive:=fun _ => Nat) 0 (fun t z => ((z:Int)-(u t.castSucc-r)).toNat) i

@[simp] theorem debt_zero {N : Nat} (u : Fin (N+1) → Int) (r : Int) : debt u r 0=0 := by simp [debt]
theorem debt_next {N : Nat} (u : Fin (N+1) → Int) (r : Int) (i : Fin N) :
    debt u r i.succ=((debt u r i.castSucc:Int)-(u i.castSucc-r)).toNat := by simp [debt]

theorem covers {N : Nat} (u : Fin (N+1) → Int) (r : Int) (s j : Fin (N+1)) (le : s≤j) :
    recaman_level_area u r s ≤ recaman_level_area u r j+(debt u r j:Int) := by
  revert le
  induction j using Fin.induction with
  | zero =>
    intro le
    have same:=le_antisymm le (Fin.zero_le s)
    subst s;simp
  | succ t ih =>
    intro le
    by_cases eq : s=t.succ
    · subst s;omega
    have sl : s≤t.castSucc := by
      have x : s.val≤t.val+1 := le
      have y : s.val≠t.val+1 := fun h => eq (Fin.ext h)
      change s.val≤t.val;omega
    have prev:=ih sl
    have inc:=recaman_level_area_step u r t
    rw [debt_next];omega

def rounded (n : Nat) : Nat := 3*((n+2)/3)
def reserve (r h : Int) (z : Nat) : Nat :=
  if h≤r then z+2 else if h=r+1 then rounded z else rounded (z-2)

theorem local_bound (r h k : Int) (z m : Nat) (walk : k=h+1 ∨ k=h-1)
    (mark : m=0 ∨ m=1 ∧ h=r+1 ∧ k=h+1 ∧ 0<z) :
    3*m + reserve r k ((z:Int)-(h-r)).toNat ≤ reserve r h z+(r-h).toNat+
      2*(if h=r+1 ∧ k=h-1 then 1 else 0) := by
  unfold reserve rounded
  rcases walk with up|down <;> rcases mark with nil|⟨one,lev,up',pos⟩ <;>
    split_ifs <;> omega

theorem layer {N : Nat} (u : Fin (N+1) → Int) (r : Int) (walk : finite_walk N u) :
    3*((finite_walk_witnessed_up_steps u).filter (fun t => u t.castSucc=r+1)).card ≤
      (∑ d : Fin N, (r-u d.castSucc).toNat) +
      2*((Finset.univ.filter (fun d : Fin N => u d.castSucc=r+1 ∧ u d.succ=u d.castSucc-1)).card+1) := by
  classical
  let W:=(finite_walk_witnessed_up_steps u).filter (fun t => u t.castSucc=r+1)
  let D:=Finset.univ.filter (fun d : Fin N => u d.castSucc=r+1 ∧ u d.succ=u d.castSucc-1)
  let P (i : Fin (N+1)):=reserve r (u i) (debt u r i)
  have step (t : Fin N) :
      3*(if t∈W then 1 else 0)+P t.succ ≤ P t.castSucc+(r-u t.castSucc).toNat+2*(if t∈D then 1 else 0) := by
    have mark : (if t∈W then 1 else 0)=0 ∨
        (if t∈W then 1 else 0)=1 ∧ u t.castSucc=r+1 ∧ u t.succ=u t.castSucc+1 ∧ 0<debt u r t.castSucc := by
      by_cases wt : t∈W
      · obtain ⟨mem,lev⟩:=Finset.mem_filter.mp wt
        obtain ⟨up,s,hs⟩:=(Finset.mem_filter.mp mem).2
        have src:=hs.2.1
        have eq : u s=r := by omega
        have val:=recaman_level_area_difference u r hs.1.le
        have win:=hs.2.2
        rw [eq] at win
        rw [win] at val
        have limit:=covers u r s _ hs.1.le
        exact Or.inr ⟨if_pos wt,lev,up,by omega⟩
      · exact Or.inl (if_neg wt)
    have b:=local_bound r _ _ _ _ (walk t) mark
    simpa only [P,debt_next,D,Finset.mem_filter,Finset.mem_univ,true_and] using b
  have total:=Finset.sum_le_sum (s:=(Finset.univ : Finset (Fin N))) (fun t _ => step t)
  simp only [Finset.sum_add_distrib,←Finset.mul_sum] at total
  have ws : (∑ t : Fin N, if t∈W then (1:Nat) else 0)=W.card := by simp
  have ds : (∑ t : Fin N, if t∈D then (1:Nat) else 0)=D.card := by simp
  rw [ws,ds] at total
  have sum:=(Fin.sum_univ_succ P).symm.trans (Fin.sum_univ_castSucc P)
  have start : P 0≤2 := by dsimp [P];rw [debt_zero];unfold reserve rounded;split_ifs <;> decide
  change 3*W.card ≤ _+2*(D.card+1)
  omega
end RecamanTripleVariation

theorem recaman_witness_layer_tripled_variation {N : Nat} (u : Fin (N+1) → Int) (r : Int) (walk : finite_walk N u) :
    3*((finite_walk_witnessed_up_steps u).filter (fun t => u t.castSucc=r+1)).card ≤
      (∑ d : Fin N, (r-u d.castSucc).toNat) +
      2*((Finset.univ.filter (fun d : Fin N => u d.castSucc=r+1 ∧ u d.succ=u d.castSucc-1)).card+1) := by
  exact RecamanTripleVariation.layer u r walk
