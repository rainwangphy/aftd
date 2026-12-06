import AFTD.Prelude
import AFTD.Kb.Tcs.WeightedBinaryBranchSpanPolynomialComplete
import AFTD.Kb.Tcs.FixedCoreRecognizableBinaryEdgeReconstruction
import AFTD.Kb.Tcs.FixedCoreRecognizableCutRootedPolynomialPair
import AFTD.Kb.Tcs.SaturatedSidePolynomialObservations
import AFTD.Kb.GameTheoryEconomics.ArenaReachableTrans

/-!
# trivalent_core_four_cut_residual_dependence

Topic: graphs   Node: acff0bfc8b3f

Provenance: helper lemma. Original fixed-core leaf-count reconstruction problem, arXiv:2612.02091v1, Conjecture 4.4 and Corollary 4.6.

On the explicit eighteen-vertex tree all of whose vertices have degree one or three, remove in turn one of four designated terminal tips. The four normalized, unweighted one-time span polynomials of the remaining component rooted at the cut neighbor are pairwise different, yet the sum of the first and fourth equals the sum of the second and third.
-/

open Polynomial WeightedBinaryBranch
namespace FourTerminalCuts

def fork (u v : Branch) : Branch := .fork 0 u v
def arm (s : Branch) : ℕ → Branch
  | 0 => s
  | n+1 => fork s (arm s n)
def longBase (s : Branch) := fork (arm s 1) (arm s 2)
def middleBase (s : Branch) := fork (arm s 1) (arm s 4)
def longFirst (s : Branch) := fork (longBase s) (arm s 3)
def middleFirst (s : Branch) := fork (middleBase s) (arm s 1)
def longSecond (s : Branch) := fork (fork s (longBase s)) (arm s 2)
def longThird (s : Branch) := fork (fork s (fork s (longBase s))) (arm s 1)

theorem relation (s : Branch) :
    (longFirst s).code+(longThird s).code=(middleFirst s).code+(longSecond s).code := by
  simp only [longFirst,longThird,middleFirst,longSecond,longBase,middleBase,arm,fork,Branch.code,stem]
  ring

noncomputable def probe : BP →+* ℚ := (evalRingHom 2).comp (evalRingHom (C (2 : ℚ)))

private theorem fork_probe (a b : Branch) : probe (fork a b).code = 1+2*(probe a.code*probe b.code-1) := by
  simp [fork,Branch.code,stem,probe]

private theorem tip_probe : probe (Branch.tip 0).code=3 := by norm_num [Branch.code,stem,probe]

theorem distinct :
    [(longFirst (.tip 0)).code,(middleFirst (.tip 0)).code,(longSecond (.tip 0)).code,
      (longThird (.tip 0)).code].Nodup := by
  apply List.Nodup.of_map (f := probe)
  norm_num [longFirst,longThird,middleFirst,longSecond,longBase,middleBase,arm,fork_probe,tip_probe]

end FourTerminalCuts

open FourTerminalCuts in
theorem four_trivalent_terminal_cuts_one_time_relation (s : Branch) :
    (longFirst s).code+(longThird s).code=(middleFirst s).code+(longSecond s).code ∧
    [(longFirst (.tip 0)).code,(middleFirst (.tip 0)).code,(longSecond (.tip 0)).code,
      (longThird (.tip 0)).code].Nodup := by exact ⟨relation s,distinct⟩


open Polynomial Finset SimpleGraph SaturatedSide SaturatedCutMetric RecoverableCut WeightedBinaryBranch FourTerminalCuts

namespace ExplicitFourCuts
set_option maxRecDepth 12000
set_option maxHeartbeats 3000000

def par : Fin 18 → Fin 18 := ![0,0,0,2,0,1,5,6,1,2,3,3,4,4,5,6,7,7]

def G : SimpleGraph (Fin 18) where
  Adj x y := x≠y ∧ (par x=y ∨ par y=x)
  symm := ⟨fun _ _ h => ⟨h.1.symm,h.2.elim Or.inr Or.inl⟩⟩
  loopless := ⟨fun _ h => h.1 rfl⟩

instance : DecidableRel G.Adj := fun x y => inferInstanceAs (Decidable (x≠y ∧ (par x=y ∨ par y=x)))

def t : Fin 10 ↪ Fin 18 where
  toFun i := ⟨i.val+8,by omega⟩
  inj' := by intro i j eq; apply Fin.ext; have h := congrArg Fin.val eq; dsimp at h; omega

theorem degrees (x : Fin 18) : G.degree x=if x.val<8 then 3 else 1 := by
  fin_cases x <;> decide

theorem tree : G.IsTree := by
  have conn : G.Connected := by
    apply G.connected_iff_exists_forall_reachable.mpr
    refine ⟨0,?_⟩
    have r0 : G.Reachable 0 0 := SimpleGraph.Reachable.rfl
    have r1 := r0.trans (show G.Adj 0 1 by decide).reachable
    have r2 := r0.trans (show G.Adj 0 2 by decide).reachable
    have r3 := r2.trans (show G.Adj 2 3 by decide).reachable
    have r4 := r0.trans (show G.Adj 0 4 by decide).reachable
    have r5 := r1.trans (show G.Adj 1 5 by decide).reachable
    have r6 := r5.trans (show G.Adj 5 6 by decide).reachable
    have r7 := r6.trans (show G.Adj 6 7 by decide).reachable
    have r8 := r1.trans (show G.Adj 1 8 by decide).reachable
    have r9 := r2.trans (show G.Adj 2 9 by decide).reachable
    have r10 := r3.trans (show G.Adj 3 10 by decide).reachable
    have r11 := r3.trans (show G.Adj 3 11 by decide).reachable
    have r12 := r4.trans (show G.Adj 4 12 by decide).reachable
    have r13 := r4.trans (show G.Adj 4 13 by decide).reachable
    have r14 := r5.trans (show G.Adj 5 14 by decide).reachable
    have r15 := r6.trans (show G.Adj 6 15 by decide).reachable
    have r16 := r7.trans (show G.Adj 7 16 by decide).reachable
    have r17 := r7.trans (show G.Adj 7 17 by decide).reachable
    intro x
    fin_cases x <;> assumption
  apply isTree_iff_connected_and_card.mpr
  refine ⟨conn,?_⟩
  have sum := G.sum_degrees_eq_twice_card_edges
  have num : (∑ x : Fin 18,if x.val<8 then 3 else 1 : ℕ)=34 := by decide
  rw [sum_congr rfl (fun x _ => degrees x),num] at sum
  rw [Nat.card_eq_fintype_card,←edgeFinset_card,Nat.card_eq_fintype_card,Fintype.card_fin]
  omega

def noMarks : Fin 0 → Fin 18 := Fin.elim0
theorem mult (x : Fin 18) : IndexedBranch.multiplicity noMarks x=0 := by simp [IndexedBranch.multiplicity]

noncomputable def residual (i : Fin 10) :=
  1+poly G t noMarks 1 (par (t i)) (univ.erase i)

def tree8 : IndexedBranch.Tree (Fin 18) := (.node 1 (.node 0 (.node 4 (.leaf 12) (.leaf 13)) (.node 2 (.leaf 9) (.node 3 (.leaf 10) (.leaf 11)))) (.node 5 (.leaf 14) (.node 6 (.leaf 15) (.node 7 (.leaf 16) (.leaf 17)))))
theorem val8 : residual 0=(longFirst (.tip 0)).code := by
  let T := tree8
  have hp : T.proper := by simp only [T,tree8,IndexedBranch.Tree.proper]; decide
  have edge : ∀ u w,(u,w)∈T.links → G.Adj u w := by decide
  have tips : ((univ : Finset (Fin 10)).erase 0).image t=T.tips := by decide
  have e := IndexedBranch.chart_code G tree t _ T hp edge tips noMarks
  have root : par (t 0)=T.top := by decide
  have mm : IndexedBranch.multiplicity noMarks=fun _ => 0 := funext mult
  unfold residual
  rw [root,e,mm,add_sub_cancel]
  rfl

def tree9 : IndexedBranch.Tree (Fin 18) := (.node 2 (.node 0 (.node 4 (.leaf 12) (.leaf 13)) (.node 1 (.leaf 8) (.node 5 (.leaf 14) (.node 6 (.leaf 15) (.node 7 (.leaf 16) (.leaf 17)))))) (.node 3 (.leaf 10) (.leaf 11)))
theorem val9 : residual 1=(middleFirst (.tip 0)).code := by
  let T := tree9
  have hp : T.proper := by simp only [T,tree9,IndexedBranch.Tree.proper]; decide
  have edge : ∀ u w,(u,w)∈T.links → G.Adj u w := by decide
  have tips : ((univ : Finset (Fin 10)).erase 1).image t=T.tips := by decide
  have e := IndexedBranch.chart_code G tree t _ T hp edge tips noMarks
  have root : par (t 1)=T.top := by decide
  have mm : IndexedBranch.multiplicity noMarks=fun _ => 0 := funext mult
  unfold residual
  rw [root,e,mm,add_sub_cancel]
  rfl

def tree14 : IndexedBranch.Tree (Fin 18) := (.node 5 (.node 1 (.leaf 8) (.node 0 (.node 4 (.leaf 12) (.leaf 13)) (.node 2 (.leaf 9) (.node 3 (.leaf 10) (.leaf 11))))) (.node 6 (.leaf 15) (.node 7 (.leaf 16) (.leaf 17))))
theorem val14 : residual 6=(longSecond (.tip 0)).code := by
  let T := tree14
  have hp : T.proper := by simp only [T,tree14,IndexedBranch.Tree.proper]; decide
  have edge : ∀ u w,(u,w)∈T.links → G.Adj u w := by decide
  have tips : ((univ : Finset (Fin 10)).erase 6).image t=T.tips := by decide
  have e := IndexedBranch.chart_code G tree t _ T hp edge tips noMarks
  have root : par (t 6)=T.top := by decide
  have mm : IndexedBranch.multiplicity noMarks=fun _ => 0 := funext mult
  unfold residual
  rw [root,e,mm,add_sub_cancel]
  rfl

def tree15 : IndexedBranch.Tree (Fin 18) := (.node 6 (.node 5 (.leaf 14) (.node 1 (.leaf 8) (.node 0 (.node 4 (.leaf 12) (.leaf 13)) (.node 2 (.leaf 9) (.node 3 (.leaf 10) (.leaf 11)))))) (.node 7 (.leaf 16) (.leaf 17)))
theorem val15 : residual 7=(longThird (.tip 0)).code := by
  let T := tree15
  have hp : T.proper := by simp only [T,tree15,IndexedBranch.Tree.proper]; decide
  have edge : ∀ u w,(u,w)∈T.links → G.Adj u w := by decide
  have tips : ((univ : Finset (Fin 10)).erase 7).image t=T.tips := by decide
  have e := IndexedBranch.chart_code G tree t _ T hp edge tips noMarks
  have root : par (t 7)=T.top := by decide
  have mm : IndexedBranch.multiplicity noMarks=fun _ => 0 := funext mult
  unfold residual
  rw [root,e,mm,add_sub_cancel]
  rfl

end ExplicitFourCuts

open Polynomial Finset SimpleGraph SaturatedSide SaturatedCutMetric RecoverableCut WeightedBinaryBranch FourTerminalCuts ExplicitFourCuts in
theorem trivalent_core_four_cut_residual_dependence :
    G.IsTree ∧ (∀ x,G.degree x=1 ∨ G.degree x=3) ∧
    residual 0+residual 7=residual 1+residual 6 ∧
    [residual 0,residual 1,residual 6,residual 7].Nodup := by
  refine ⟨tree,fun x => ?_,?_,?_⟩
  · rw [degrees]; split <;> simp
  · rw [val8,val9,val14,val15]
    exact relation _
  · rw [val8,val9,val14,val15]
    exact FourTerminalCuts.distinct
