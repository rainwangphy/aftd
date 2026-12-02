import AFTD.Prelude
import AFTD.Kb.Tcs.SupertokenCycleFixedDirectionCounterexample
import AFTD.Kb.Tcs.ThreeTokenOddCycleMatchingBoundNegation
import AFTD.Kb.Tcs.SupertokenCycleTwoEndedEscapeCounterexample
import AFTD.Kb.Tcs.SupertokenGraph

/-!
# supertoken_cycle_one_vacancy_reflection_requires_reversal

Topic: graphs   Node: ccc016d28ee0

Provenance: helper lemma. Independent routing argument for Conjecture 4.5 of arXiv:2611.06275, OP-1169.

With one vacancy on the capacity-two five-cycle a pile reflection can be realized in eighteen moves, but every walk between these endpoints of at most eighteen moves makes at least one label use both directions.
-/

open SimpleGraph Finset Fin.CommRing
set_option maxRecDepth 65000
namespace OneVacancyReflection
def src : SupertokenBarriers.C 5 9 2 := ⟨![0,1,1,2,2,3,3,4,4],by decide⟩
def dst : SupertokenBarriers.C 5 9 2 := ⟨![2,1,1,0,0,4,4,3,3],by decide⟩
def fails (a b c d e f g h j : Bool) := SupertokenBarriers.dsearch 2 ![a,b,c,d,e,f,g,h,j] dst.val 18 src.val=false
end OneVacancyReflection
namespace OneVacancyReflection
set_option maxHeartbeats 2000000 in
theorem case0000 : ∀ e f g h j : Bool, fails false false false false e f g h j := by unfold fails; decide
end OneVacancyReflection
namespace OneVacancyReflection
set_option maxHeartbeats 2000000 in
theorem case0001 : ∀ e f g h j : Bool, fails false false false true e f g h j := by unfold fails; decide
end OneVacancyReflection
namespace OneVacancyReflection
set_option maxHeartbeats 2000000 in
theorem case0010 : ∀ e f g h j : Bool, fails false false true false e f g h j := by unfold fails; decide
end OneVacancyReflection
namespace OneVacancyReflection
set_option maxHeartbeats 2000000 in
theorem case0011 : ∀ e f g h j : Bool, fails false false true true e f g h j := by unfold fails; decide
end OneVacancyReflection
namespace OneVacancyReflection
set_option maxHeartbeats 2000000 in
theorem case0100 : ∀ e f g h j : Bool, fails false true false false e f g h j := by unfold fails; decide
end OneVacancyReflection
namespace OneVacancyReflection
set_option maxHeartbeats 2000000 in
theorem case0101 : ∀ e f g h j : Bool, fails false true false true e f g h j := by unfold fails; decide
end OneVacancyReflection
namespace OneVacancyReflection
set_option maxHeartbeats 2000000 in
theorem case0110 : ∀ e f g h j : Bool, fails false true true false e f g h j := by unfold fails; decide
end OneVacancyReflection
namespace OneVacancyReflection
set_option maxHeartbeats 2000000 in
theorem case0111 : ∀ e f g h j : Bool, fails false true true true e f g h j := by unfold fails; decide
end OneVacancyReflection
namespace OneVacancyReflection
set_option maxHeartbeats 2000000 in
theorem case1000 : ∀ e f g h j : Bool, fails true false false false e f g h j := by unfold fails; decide
end OneVacancyReflection
namespace OneVacancyReflection
set_option maxHeartbeats 2000000 in
theorem case1001 : ∀ e f g h j : Bool, fails true false false true e f g h j := by unfold fails; decide
end OneVacancyReflection
namespace OneVacancyReflection
set_option maxHeartbeats 2000000 in
theorem case1010 : ∀ e f g h j : Bool, fails true false true false e f g h j := by unfold fails; decide
end OneVacancyReflection
namespace OneVacancyReflection
set_option maxHeartbeats 2000000 in
theorem case1011 : ∀ e f g h j : Bool, fails true false true true e f g h j := by unfold fails; decide
end OneVacancyReflection
namespace OneVacancyReflection
set_option maxHeartbeats 2000000 in
theorem case1100 : ∀ e f g h j : Bool, fails true true false false e f g h j := by unfold fails; decide
end OneVacancyReflection
namespace OneVacancyReflection
set_option maxHeartbeats 2000000 in
theorem case1101 : ∀ e f g h j : Bool, fails true true false true e f g h j := by unfold fails; decide
end OneVacancyReflection
namespace OneVacancyReflection
set_option maxHeartbeats 2000000 in
theorem case1110 : ∀ e f g h j : Bool, fails true true true false e f g h j := by unfold fails; decide
end OneVacancyReflection
namespace OneVacancyReflection
set_option maxHeartbeats 2000000 in
theorem case1111 : ∀ e f g h j : Bool, fails true true true true e f g h j := by unfold fails; decide
end OneVacancyReflection
namespace OneVacancyReflection
theorem all_signs (d : Fin 9→Bool) : SupertokenBarriers.dsearch 2 d dst.val 18 src.val=false := by
  have check (a b c d e f g h j : Bool) : fails a b c d e f g h j := by
    cases a <;> cases b <;> cases c <;> cases d
    · apply case0000
    · apply case0001
    · apply case0010
    · apply case0011
    · apply case0100
    · apply case0101
    · apply case0110
    · apply case0111
    · apply case1000
    · apply case1001
    · apply case1010
    · apply case1011
    · apply case1100
    · apply case1101
    · apply case1110
    · apply case1111
  have eq : d=![d 0,d 1,d 2,d 3,d 4,d 5,d 6,d 7,d 8] := by funext i; fin_cases i <;> rfl
  rw [eq]; apply check
theorem path : ∃ p : (supertoken_graph (cycleGraph 5) 9 2).Walk src dst, p.length=18 := by
  let z1 : SupertokenBarriers.C 5 9 2 := ⟨![0,0,1,2,2,3,3,4,4],by decide⟩
  have a1 : (supertoken_graph (cycleGraph 5) 9 2).Adj src z1 := ⟨1,by decide,by decide⟩
  let z2 : SupertokenBarriers.C 5 9 2 := ⟨![0,0,1,1,2,3,3,4,4],by decide⟩
  have a2 : (supertoken_graph (cycleGraph 5) 9 2).Adj z1 z2 := ⟨3,by decide,by decide⟩
  let z3 : SupertokenBarriers.C 5 9 2 := ⟨![0,0,2,1,2,3,3,4,4],by decide⟩
  have a3 : (supertoken_graph (cycleGraph 5) 9 2).Adj z2 z3 := ⟨2,by decide,by decide⟩
  let z4 : SupertokenBarriers.C 5 9 2 := ⟨![1,0,2,1,2,3,3,4,4],by decide⟩
  have a4 : (supertoken_graph (cycleGraph 5) 9 2).Adj z3 z4 := ⟨0,by decide,by decide⟩
  let z5 : SupertokenBarriers.C 5 9 2 := ⟨![1,0,2,0,2,3,3,4,4],by decide⟩
  have a5 : (supertoken_graph (cycleGraph 5) 9 2).Adj z4 z5 := ⟨3,by decide,by decide⟩
  let z6 : SupertokenBarriers.C 5 9 2 := ⟨![1,0,2,0,1,3,3,4,4],by decide⟩
  have a6 : (supertoken_graph (cycleGraph 5) 9 2).Adj z5 z6 := ⟨4,by decide,by decide⟩
  let z7 : SupertokenBarriers.C 5 9 2 := ⟨![2,0,2,0,1,3,3,4,4],by decide⟩
  have a7 : (supertoken_graph (cycleGraph 5) 9 2).Adj z6 z7 := ⟨0,by decide,by decide⟩
  let z8 : SupertokenBarriers.C 5 9 2 := ⟨![2,1,2,0,1,3,3,4,4],by decide⟩
  have a8 : (supertoken_graph (cycleGraph 5) 9 2).Adj z7 z8 := ⟨1,by decide,by decide⟩
  let z9 : SupertokenBarriers.C 5 9 2 := ⟨![2,1,2,0,0,3,3,4,4],by decide⟩
  have a9 : (supertoken_graph (cycleGraph 5) 9 2).Adj z8 z9 := ⟨4,by decide,by decide⟩
  let z10 : SupertokenBarriers.C 5 9 2 := ⟨![2,1,1,0,0,3,3,4,4],by decide⟩
  have a10 : (supertoken_graph (cycleGraph 5) 9 2).Adj z9 z10 := ⟨2,by decide,by decide⟩
  let z11 : SupertokenBarriers.C 5 9 2 := ⟨![2,1,1,0,0,2,3,4,4],by decide⟩
  have a11 : (supertoken_graph (cycleGraph 5) 9 2).Adj z10 z11 := ⟨5,by decide,by decide⟩
  let z12 : SupertokenBarriers.C 5 9 2 := ⟨![2,1,1,0,0,2,3,3,4],by decide⟩
  have a12 : (supertoken_graph (cycleGraph 5) 9 2).Adj z11 z12 := ⟨7,by decide,by decide⟩
  let z13 : SupertokenBarriers.C 5 9 2 := ⟨![2,1,1,0,0,2,4,3,4],by decide⟩
  have a13 : (supertoken_graph (cycleGraph 5) 9 2).Adj z12 z13 := ⟨6,by decide,by decide⟩
  let z14 : SupertokenBarriers.C 5 9 2 := ⟨![2,1,1,0,0,3,4,3,4],by decide⟩
  have a14 : (supertoken_graph (cycleGraph 5) 9 2).Adj z13 z14 := ⟨5,by decide,by decide⟩
  let z15 : SupertokenBarriers.C 5 9 2 := ⟨![2,1,1,0,0,3,4,2,4],by decide⟩
  have a15 : (supertoken_graph (cycleGraph 5) 9 2).Adj z14 z15 := ⟨7,by decide,by decide⟩
  let z16 : SupertokenBarriers.C 5 9 2 := ⟨![2,1,1,0,0,3,4,2,3],by decide⟩
  have a16 : (supertoken_graph (cycleGraph 5) 9 2).Adj z15 z16 := ⟨8,by decide,by decide⟩
  let z17 : SupertokenBarriers.C 5 9 2 := ⟨![2,1,1,0,0,4,4,2,3],by decide⟩
  have a17 : (supertoken_graph (cycleGraph 5) 9 2).Adj z16 z17 := ⟨5,by decide,by decide⟩
  have a18 : (supertoken_graph (cycleGraph 5) 9 2).Adj z17 dst := ⟨7,by decide,by decide⟩
  exact ⟨Walk.cons a1 (Walk.cons a2 (Walk.cons a3 (Walk.cons a4 (Walk.cons a5 (Walk.cons a6 (Walk.cons a7 (Walk.cons a8 (Walk.cons a9 (Walk.cons a10 (Walk.cons a11 (Walk.cons a12 (Walk.cons a13 (Walk.cons a14 (Walk.cons a15 (Walk.cons a16 (Walk.cons a17 (Walk.cons a18 (Walk.nil)))))))))))))))))),rfl⟩
end OneVacancyReflection
open OneVacancyReflection

theorem supertoken_cycle_one_vacancy_reflection_requires_reversal :
    let x : {g : Fin 9→Fin 5 // ∀v, (Finset.univ.filter fun i => g i=v).card ≤ 2} := ⟨![0,1,1,2,2,3,3,4,4],by decide⟩
    let y : {g : Fin 9→Fin 5 // ∀v, (Finset.univ.filter fun i => g i=v).card ≤ 2} := ⟨![2,1,1,0,0,4,4,3,3],by decide⟩
    (∃ p : (supertoken_graph (SimpleGraph.cycleGraph 5) 9 2).Walk x y,p.length=18) ∧
    ∀ p : (supertoken_graph (SimpleGraph.cycleGraph 5) 9 2).Walk x y,p.length ≤ 18 →
      ∀ sg : Fin 9→Bool, ¬p.support.IsChain (fun a b => ∀ i, a.val i≠b.val i →
        b.val i=if sg i then a.val i+1 else a.val i-1) := by
  refine ⟨path,?_⟩
  intro p hp sg ok
  have lip (i : Fin 9) (v : Fin 5) : SupertokenBarriers.tax sg dst.val i v ≤
      SupertokenBarriers.tax sg dst.val i (SupertokenBarriers.dest sg i v)+1 := by
    cases z : sg i <;> simp only [SupertokenBarriers.tax,SupertokenBarriers.dest,z,Bool.false_eq_true,
      if_neg,if_false,if_pos,if_true]
    all_goals fin_cases i <;> fin_cases v <;> decide
  have yes := SupertokenBarriers.directed_search sg dst lip 18 src p hp ok
  rw [all_signs] at yes; contradiction
