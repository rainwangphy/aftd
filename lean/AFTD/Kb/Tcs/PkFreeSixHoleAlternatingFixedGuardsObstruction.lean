import AFTD.Prelude
import AFTD.Kb.Tcs.PkFreeHoleTwoMobileFixedBlockObstruction
import AFTD.Kb.Tcs.PkFreeHoleRotationReleasesGuard
import AFTD.Kb.Tcs.IsPkFree
import AFTD.Kb.Tcs.CopsCanWinFrom
import AFTD.Kb.Tcs.ThreeTokenOddCycleMatchingBoundNegation
import AFTD.Kb.GameTheoryEconomics.ArenaReachableTrans
import AFTD.Kb.Tcs.G

/-!
# pk_free_six_hole_alternating_fixed_guards_obstruction

Topic: graphs   Node: 81dfdea39f7b

Provenance: helper lemma. OP-606, arXiv:2610.36290, Conjecture 1.1.

A connected graph on 18 vertices with no induced six-vertex path has an induced six-cycle and a robber outside its closed neighborhood. Two mobile cops starting anywhere on the cycle cannot win even with additional stationary guards on all three odd cycle sites. The unrestricted three-cop block wins from the same robber vertex.
-/

set_option maxRecDepth 12000
set_option maxHeartbeats 7000000

namespace Op606SixGuard

def row : Fin 18 → ℕ := ![994,5,970,20,1000,17,177173,239637,218133,93205,35648,136832,76096,21184,172800,83136,37760,18880]

def graph : SimpleGraph (Fin 18) where
  Adj x y := (row x).testBit y.val = true
  symm := ⟨by decide⟩
  loopless := ⟨by decide⟩

instance : DecidableRel graph.Adj := fun x y =>
  inferInstanceAs (Decidable ((row x).testBit y.val = true))

def site (j : Fin 6) : Fin 18 := ⟨j.val,by omega⟩

def hole : SimpleGraph.cycleGraph 6 ↪g graph where
  toFun := site
  inj' := fun _ _ h => Fin.ext (congrArg (fun v : Fin 18 => v.val) h)
  map_rel_iff' := by decide

def rowRank : Fin 18 → ℕ := ![0,1,2,3,2,1,1,1,1,1,2,2,2,2,2,2,2,2]

theorem conn : graph.Connected := by
  have layer : ∀ x : Fin 18, x.val≠0 → ∃ y, graph.Adj y x ∧ ((rowRank y) < (rowRank x)) := by decide
  have root (x : Fin 18) : graph.Reachable 0 x := by
    induction hn : rowRank x using Nat.strong_induction_on generalizing x with
    | h n ih =>
      by_cases h : x=0
      · subst x; exact SimpleGraph.Reachable.rfl
      · obtain ⟨y,e,lt⟩ := layer x (fun h0 => h (Fin.ext h0))
        exact (ih _ (hn ▸ lt) y rfl).trans e.reachable
  exact ⟨fun x y => (root x).symm.trans (root y)⟩

theorem no6 : IsPkFree graph 6 := by
  apply Op606Chambers.no_path_of_dead _ (by decide)
  decide

def avoid (x r : Fin 18) : Prop := x≠r ∧ ¬graph.Adj x r
instance (x r : Fin 18) : Decidable (avoid x r) := by unfold avoid; infer_instance

theorem escape (a b r : Fin 18) (hr : 6≤r.val) (ha : avoid a r) (hb : avoid b r) :
    ¬op606TwoMobileWin graph {v | v.val=1 ∨ v.val=3 ∨ v.val=5} a b r := by
  have safeGuard : ∀ (x r : Fin 18), (x.val=1 ∨ x.val=3 ∨ x.val=5) → 6≤r.val → avoid x r := by decide
  have reply : ∀ (r x y : Fin 18), 6≤r.val → x≠r → y≠r →
      ∃ z, (z=r ∨ graph.Adj r z) ∧ 6≤z.val ∧ avoid x z ∧ avoid y z := by decide
  intro win
  induction win with
  | catchNow h =>
    rcases h with ⟨v,hv,cap⟩|h|h|h|h
    · exact cap.elim (safeGuard v _ hv hr).1 (safeGuard v _ hv hr).2
    · exact ha.1 h
    · exact ha.2 h
    · exact hb.1 h
    · exact hb.2 h
  | @step a b r x y hx hy _ ih =>
    have ne (c u : Fin 18) (h : avoid c r) (move : u=c ∨ graph.Adj c u) : u≠r := by
      rintro rfl
      exact move.elim (fun e => h.1 e.symm) h.2
    obtain ⟨z,hz,hl,hx',hy'⟩ := reply r x y hr (ne _ _ ha hx) (ne _ _ hb hy)
    exact ih z hz hl hx' hy'

theorem openWin : CopsCanWinFrom graph 3 ![site 3,site 4,site 5] 10 := by
  let C : Fin 3 → Fin 18 := ![site 3,site 4,site 5]
  let D : Fin 3 → Fin 18 := ![2,3,0]
  have mv : ∀ i, D i=C i ∨ graph.Adj (C i) (D i) := by decide
  have replies : ∀ r, r=10 ∨ graph.Adj 10 r →
      (∃ i, D i=r ∨ graph.Adj (D i) r) ∨
      ∃ e : Fin 2, ∀ z, z=r ∨ graph.Adj r z → ∃ i : Fin 3,
        (![6,2,if e=0 then 7 else 8] : Fin 3 → Fin 18) i=z ∨
          graph.Adj ((![6,2,if e=0 then 7 else 8] : Fin 3 → Fin 18) i) z := by decide
  have mov : ∀ (e : Fin 2) (i : Fin 3),
      (![6,2,if e=0 then 7 else 8] : Fin 3 → Fin 18) i=D i ∨
      graph.Adj (D i) ((![6,2,if e=0 then 7 else 8] : Fin 3 → Fin 18) i) := by decide
  apply CopsCanWinFrom.step _ _ D mv
  intro r hr
  rcases replies r hr with cap|⟨e,good⟩
  · exact Op606Rotation.covered_win cap
  · exact CopsCanWinFrom.step _ _ _ (mov e) (fun z hz => Op606Rotation.covered_win (good z hz))

end Op606SixGuard

theorem pk_free_six_hole_alternating_fixed_guards_obstruction :
    ∃ (G : SimpleGraph (Fin 18)) (_ : G.Connected) (_ : IsPkFree G 6)
      (f : SimpleGraph.cycleGraph 6 ↪g G) (r : Fin 18),
      (∀ j, r≠f j ∧ ¬G.Adj r (f j)) ∧
      (∀ j l, ¬op606TwoMobileWin G {f 1,f 3,f 5} (f j) (f l) r) ∧
      CopsCanWinFrom G 3 ![f 3,f 4,f 5] r := by
  refine ⟨Op606SixGuard.graph,Op606SixGuard.conn,Op606SixGuard.no6,Op606SixGuard.hole,10,?_,?_,Op606SixGuard.openWin⟩
  · decide
  · intro j l
    have eq : ({Op606SixGuard.hole 1, Op606SixGuard.hole 3, Op606SixGuard.hole 5} : Set (Fin 18)) =
        {v | v.val=1 ∨ v.val=3 ∨ v.val=5} := by
      ext v
      change (v=Op606SixGuard.site 1 ∨ v=Op606SixGuard.site 3 ∨ v=Op606SixGuard.site 5) ↔ _
      simp only [Fin.ext_iff]
      rfl
    rw [eq]
    have far : ∀ j, Op606SixGuard.avoid (Op606SixGuard.site j) 10 := by decide
    exact Op606SixGuard.escape _ _ _ (by decide) (far j) (far l)
