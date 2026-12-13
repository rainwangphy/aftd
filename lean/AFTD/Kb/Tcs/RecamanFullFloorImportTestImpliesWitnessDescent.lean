import AFTD.Prelude
import AFTD.Kb.Tcs.RecamanFullFloorImportReceiverBudget
import AFTD.Kb.Tcs.RecamanAscendingBridgeTestIffWitnessDescent
import AFTD.Kb.Tcs.RecamanTwoExtremeDonorsSufficeForPermanentAscentBudget
import AFTD.Kb.Tcs.FiniteWalkWitnessedUpSteps
import AFTD.Kb.Tcs.RecamanSharpBlockLanguageScore
import AFTD.Kb.Tcs.RecamanArbitrarySharpBlockConcatenation
import AFTD.Kb.Tcs.FiniteWalk
import AFTD.Kb.Tcs.RecamanPermanentAscentFloorReadingSpacing
import AFTD.Kb.Tcs.FiniteWalkDownSteps
import AFTD.Kb.Tcs.M

/-!
# recaman_full_floor_import_test_implies_witness_descent

Topic: combinatorics   Node: 02737cbc9643

Provenance: helper lemma. OP-2872; arXiv:2612.03291v1 §§7, 9.2. AFTD extreme-floor reduction.

If all normalized ascending sign bridges satisfy the all-demand receiver inequality, the number of witnessed rises in every finite integer unit walk is at most its descents. This condition depends only on the receiver word.
-/

namespace RecamanFullReceiver
open RecamanWordInterface RecamanFullImports RecamanSharp RecamanProgram

theorem encode {N : Nat} (u : Fin (N+1) → Int) (walk : finite_walk N u) (start : u 0=0) :
    ∃ w : List Bool, w.length=N ∧ ∀ i : Fin (N+1), atHeight w i.val=u i := by
  let w:=List.ofFn (fun t : Fin N => decide (u t.succ=u t.castSucc+1))
  have len : w.length=N := by simp [w]
  refine ⟨w,len,?_⟩
  intro i
  induction i using Fin.induction with
  | zero => exact start.symm
  | succ t ih =>
    change atHeight w (t.val+1)=u t.succ
    have bound : t.val<w.length := by rw [len];exact t.isLt
    have sign : w[t.val]?.getD false=decide (u t.succ=u t.castSucc+1) := by
      simp [w,List.getElem?_eq_getElem bound,t.isLt]
    rw [nextH _ _ bound,sign]
    change atHeight w t.val=u t.castSucc at ih
    rw [ih]
    rcases walk t with up|dn
    · simp [up]
    · have ne : u t.succ≠u t.castSucc+1 := by omega
      simp [ne];omega

theorem slack (l : List Nat) : total (1::l)+1<2^((1::l).length+1) := by
  have fee1 : fee 1=1 := rfl
  change fee 1+total l+1 < 2^(l.length+1+1)
  rw [fee1]
  have lim:=total_bound l
  have grow (n : Nat) : 3*n+2<2^(n+1+1) := by
    induction n with
    | zero => decide
    | succ n ih => simp only [pow_succ] at ih ⊢;omega
  have :=grow l.length
  omega

theorem word_result (w : List Bool) (test : full w) : score [] w≤w.count false := by
  obtain ⟨l,_,_,test⟩:=test
  have cap:=slack l
  have lower : 2^(score [] (w++[true])+(1::l).length) ≤
      ((roofDown w).card+1)*2^(score [] (w++[true])+(1::l).length) := by
    exact Nat.le_mul_of_pos_left _ (by omega)
  have costpos : 0<2^(w.count false) := by positivity
  have upper:=Nat.mul_lt_mul_of_pos_right cap costpos
  have b:=(lower.trans test).trans_lt upper
  rw [←pow_add] at b
  have step : score [] (w++[true])+(1::l).length < (1::l).length+1+w.count false := by
    by_contra! no
    exact (not_le_of_gt b) (Nat.pow_le_pow_right (by decide) no)
  have scoreLe : score [] w ≤ score [] (w++[true]) := by rw [score_append];omega
  omega

theorem global (all : ∀ w : List Bool, (∀ i, 0≤path w i ∧ path w i≤path w (Fin.last w.length)) → full w) :
    ∀ (N : Nat) (u : Fin (N+1) → Int), finite_walk N u →
      (finite_walk_witnessed_up_steps u).card≤(finite_walk_down_steps u).card := by
  apply recaman_ascending_bridge_test_iff_witness_descent.mpr
  intro H M u walk start finish bd
  obtain ⟨w,eq,same⟩:=encode u walk start
  subst M
  have repr : path w=u := funext same
  rw [←repr,score_card,down_card]
  apply word_result w (all w ?_)
  intro i
  rw [repr,finish]
  exact bd i
end RecamanFullReceiver

theorem recaman_full_floor_import_test_implies_witness_descent
    (test : ∀ w : List Bool, (∀ i, 0≤RecamanSharp.path w i ∧ RecamanSharp.path w i≤RecamanSharp.path w (Fin.last w.length)) →
       recaman_full_floor_import_receiver_budget w) (N : Nat) (u : Fin (N+1) → Int) (walk : finite_walk N u) :
    (finite_walk_witnessed_up_steps u).card≤(finite_walk_down_steps u).card := by
  exact RecamanFullReceiver.global test N u walk
