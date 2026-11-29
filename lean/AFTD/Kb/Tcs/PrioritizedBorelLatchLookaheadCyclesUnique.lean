import AFTD.Prelude
import AFTD.Kb.Tcs.Op1385StateWalk
import AFTD.Kb.Tcs.Op1385LatchLookaheadStep
import AFTD.Kb.GameTheoryEconomics.LinearOrderToTotalPreorder
import AFTD.Kb.GameTheoryEconomics.TotalPreorder

/-!
# prioritized_borel_latch_lookahead_cycles_unique

Topic: automata   Node: 731749317b8b

Provenance: helper lemma. arXiv:2611.10136, Conjecture 19. A four-state separation example for OP-1385, experiment 44458.

In the four-state latch and lookahead graph, two closed state walks from the same state spelling the same public word coincide.
-/

theorem prioritized_borel_latch_lookahead_cycles_unique
    (p : Bool × Bool) (xs ys : List (Bool × (Bool × Bool)))
    (hx : Op1385StateWalk op1385LatchLookaheadStep p xs p)
    (hy : Op1385StateWalk op1385LatchLookaheadStep p ys p)
    (hword : xs.map Prod.fst = ys.map Prod.fst) : xs = ys := by
  let bit (a : Bool × (Bool × Bool)) := a.2.2
  have props {z q} (h : Op1385StateWalk op1385LatchLookaheadStep p z q) :
      p.1 ≤ q.1 ∧ (∀ a ∈ z, p.1 ≤ a.2.1 ∧ a.2.1 ≤ q.1) ∧
      p.2 :: z.map bit = z.map Prod.fst ++ [q.2] := by
    induction h with
    | root => simp
    | @step z q h b r he ih =>
      obtain ⟨hlo,hr,hmap⟩ := ih
      obtain ⟨hinc,hb⟩ := he
      refine ⟨hlo.trans hinc,?_,?_⟩
      · intro a ha
        rcases List.mem_append.mp ha with ha | ha
        · exact ⟨(hr a ha).1,(hr a ha).2.trans hinc⟩
        · have h := List.mem_singleton.mp ha
          subst a
          exact ⟨hlo.trans hinc,le_rfl⟩
      · simpa [bit,List.append_assoc,hb] using congrArg (fun l => l ++ [r.2]) hmap
  have hbits : xs.map bit = ys.map bit := by
    exact (List.cons.inj (show p.2 :: xs.map bit = p.2 :: ys.map bit by
      rw [(props hx).2.2,(props hy).2.2,hword])).2
  apply List.ext_getElem
  · simpa using congrArg List.length hword
  · intro i hi hj
    have dirs := congrArg (fun l => l[i]?) hword
    have bits := congrArg (fun l => l[i]?) hbits
    have hd : xs[i].1 = ys[i].1 := by simpa [List.getElem?_eq_getElem,hi,hj] using dirs
    have hb : xs[i].2.2 = ys[i].2.2 := by simpa [List.getElem?_eq_getElem,hi,hj,bit] using bits
    have a := (props hx).2.1 _ (List.getElem_mem hi)
    have b := (props hy).2.1 _ (List.getElem_mem hj)
    exact Prod.ext hd (Prod.ext ((le_antisymm a.2 a.1).trans (le_antisymm b.2 b.1).symm) hb)
