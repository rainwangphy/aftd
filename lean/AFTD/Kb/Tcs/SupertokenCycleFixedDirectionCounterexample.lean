import AFTD.Prelude
import AFTD.Kb.Tcs.SupertokenCycleTwoEndedEscapeCounterexample
import AFTD.Kb.Tcs.SupertokenGraph
import AFTD.Kb.Tcs.Support
import AFTD.Kb.Tcs.C

/-!
# supertoken_cycle_fixed_direction_counterexample

Topic: graphs   Node: 0b184360251d

Provenance: helper lemma. Independent finite obstruction to a proposed routing criterion for arXiv:2611.06275, Conjecture 4.5 (OP-1169).

On the five-cycle with capacity two, four fixed-endpoint labels surround a fifth label that needs to move two edges. The constrained distance is four, and every route of at most eleven moves forces some label to move in both directions.
-/

open SimpleGraph Finset Fin.CommRing
set_option maxRecDepth 100000
set_option maxHeartbeats 4000000
namespace SupertokenBarriers
variable {n k s : ℕ} [NeZero n]
abbrev dest (d : Fin k→Bool) (i : Fin k) (v : Fin n) := if d i then v+1 else v-1
abbrev respects (d : Fin k→Bool) (x z : C n k s) :=
  ∀ i, x.val i≠z.val i → z.val i=dest d i (x.val i)
abbrev tax (d : Fin k→Bool) (y : Fin k→Fin n) (i : Fin k) (v : Fin n) :=
  if d i then (y i-v).val else (v-y i).val
def dsearch (s : ℕ) (d : Fin k→Bool) (y : Fin k→Fin n) : ℕ→(Fin k→Fin n)→Bool
  | 0,x => decide (x=y)
  | b+1,x => decide ((∑ j, tax d y j (x j)) ≤ b+1) && (decide (x=y) ||
      (List.finRange k).any (fun i => decide (load x (dest d i (x i)) < s) &&
        dsearch s d y b (Function.update x i (dest d i (x i)))))
private theorem directed_low (d : Fin k→Bool) (y : C n k s)
    (lip : ∀ i (v : Fin n), tax d y.val i v ≤ tax d y.val i (dest d i v)+1)
    {x : C n k s} (p : (supertoken_graph (cycleGraph n) k s).Walk x y)
    (ok : p.support.IsChain (respects d)) :
    ∑ j, tax d y.val j (x.val j) ≤ p.length := by
  induction p with
  | nil => simp [tax]
  | @cons z t w ad p ih =>
    have e : respects d z t ∧ p.support.IsChain (respects d) := by
      rw [Walk.support_cons,← p.cons_tail_support,List.isChain_cons_cons,p.cons_tail_support] at ok
      exact ok
    have rem := ih lip e.2
    obtain ⟨i,adj,same⟩ := ad
    have mv := e.1 i adj.ne
    have inc := lip i (z.val i)
    rw [←mv] at inc
    have f : ∑ j ∈ univ.erase i, tax d w.val j (z.val j)=
        ∑ j ∈ univ.erase i, tax d w.val j (t.val j) :=
      sum_congr rfl fun j hj => by rw [same j (ne_of_mem_erase hj)]
    have dec (g : Fin k→ℕ) : (∑ j, g j)=(∑ j ∈ univ.erase i, g j)+g i :=
      (sum_erase_add _ g (mem_univ i)).symm
    rw [dec (fun j => tax d w.val j (t.val j))] at rem
    rw [dec (fun j => tax d w.val j (z.val j))]
    change _ ≤ p.length+1
    rw [f]; omega
theorem directed_search (d : Fin k→Bool) (y : C n k s)
    (lip : ∀ i (v : Fin n), tax d y.val i v ≤ tax d y.val i (dest d i v)+1)
    (b : ℕ) (x : C n k s) (p : (supertoken_graph (cycleGraph n) k s).Walk x y)
    (h : p.length ≤ b) (ok : p.support.IsChain (respects d)) :
    dsearch s d y.val b x.val=true := by
  induction b generalizing x with
  | zero =>
    cases p with
    | nil => simp [dsearch]
    | cons _ _ => simp at h
  | succ b ih =>
    have lb := (directed_low d y lip p ok).trans h
    simp only [dsearch,decide_eq_true lb,Bool.true_and,Bool.or_eq_true,decide_eq_true_eq]
    cases p with
    | nil => exact Or.inl rfl
    | @cons z t w ad p =>
      rw [Walk.support_cons,← p.cons_tail_support,List.isChain_cons_cons,p.cons_tail_support] at ok
      obtain ⟨i,adj,eq,free⟩ := unroll ad
      have mv := ok.1 i adj.ne
      apply Or.inr
      apply List.any_eq_true.mpr
      refine ⟨i,by simp,?_⟩
      rw [←mv,←eq]
      simp only [Bool.and_eq_true,decide_eq_true_eq]
      exact ⟨free,ih t p (by simpa using h) ok.2⟩
private theorem all_signs {P : (Fin 5→Bool)→Prop}
    (h : ∀ a b c d e : Bool, P ![a,b,c,d,e]) (s : Fin 5→Bool) : P s := by
  have eq : s=![s 0,s 1,s 2,s 3,s 4] := by funext i; fin_cases i <;> rfl
  rw [eq]; apply h
end SupertokenBarriers

theorem supertoken_cycle_fixed_direction_counterexample :
    let x : {g : Fin 5→Fin 5 // ∀ v, (Finset.univ.filter fun i => g i=v).card ≤ 2} :=
      ⟨![0,0,1,2,2],by decide⟩
    let y : {g : Fin 5→Fin 5 // ∀ v, (Finset.univ.filter fun i => g i=v).card ≤ 2} :=
      ⟨![0,0,3,2,2],by decide⟩
    (supertoken_graph (SimpleGraph.cycleGraph 5) 5 2).dist x y=4 ∧
      ∀ p : (supertoken_graph (SimpleGraph.cycleGraph 5) 5 2).Walk x y, p.length ≤ 11 →
      ∀ sg : Fin 5→Bool, ¬p.support.IsChain (fun a b => ∀ i, a.val i≠b.val i →
        b.val i=if sg i then a.val i+1 else a.val i-1) := by
  dsimp only
  let x : SupertokenBarriers.C 5 5 2 := ⟨![0,0,1,2,2],by decide⟩
  let y : SupertokenBarriers.C 5 5 2 := ⟨![0,0,3,2,2],by decide⟩
  constructor
  · obtain ⟨⟨p,hp⟩,all⟩ := SupertokenBarriers.witness (by decide) x y 3 (by decide) (by decide) (by decide)
    obtain ⟨q,hq⟩ := p.reachable.exists_walk_length_eq_dist
    have := all q
    have := SimpleGraph.dist_le p
    change (supertoken_graph (cycleGraph 5) 5 2).dist x y=4
    omega
  · intro p hp sg ok
    have no : SupertokenBarriers.dsearch 2 sg y.val 11 x.val=false := by
      apply SupertokenBarriers.all_signs _ sg
      decide
    have lip : ∀ i (v : Fin 5), SupertokenBarriers.tax sg y.val i v≤
        SupertokenBarriers.tax sg y.val i (SupertokenBarriers.dest sg i v)+1 := by
      intro i v
      cases h : sg i <;> simp only [SupertokenBarriers.tax,SupertokenBarriers.dest,h,Bool.false_eq_true,
        if_neg,if_false,if_pos,if_true]
      all_goals fin_cases i <;> fin_cases v <;> decide
    have yes := SupertokenBarriers.directed_search sg y lip 11 x p hp ok
    simp [no] at yes
