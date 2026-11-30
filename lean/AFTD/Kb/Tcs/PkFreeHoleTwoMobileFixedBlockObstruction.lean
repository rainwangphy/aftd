import AFTD.Prelude
import AFTD.Kb.Tcs.PkFreeHoleTwoStationaryGuardsObstruction
import AFTD.Kb.Tcs.IsPkFree
import AFTD.Kb.Tcs.CopsCanWinFrom
import AFTD.Kb.Tcs.ThreeTokenOddCycleMatchingBoundNegation
import AFTD.Kb.GameTheoryEconomics.ArenaReachableTrans
import AFTD.Kb.Tcs.G

/-!
# pk_free_hole_two_mobile_fixed_block_obstruction

Topic: graphs   Node: 44f7b0a81029

Provenance: helper lemma. OP-606, arXiv:2610.36290, Conjecture 1.1.

A connected 23-vertex graph with no induced eight-vertex path has an eight-hole and a deep robber. Leaving cops permanently at sites five through seven and starting any two mobile cops on the hole fails, even allowing a stationary cop to make the capture. From the prescribed five-cop placement unrestricted play succeeds.
-/

set_option maxRecDepth 12000
set_option maxHeartbeats 7000000

/-- Two mobile cops with a set of stationary cops. A stationary cop may take the final step. -/
inductive op606TwoMobileWin {V : Type*} (G : SimpleGraph V) (guards : Set V) : V → V → V → Prop where
  | catchNow {a b r} (h : (∃ v∈guards, v=r ∨ G.Adj v r) ∨ a=r ∨ G.Adj a r ∨ b=r ∨ G.Adj b r) :
      op606TwoMobileWin G guards a b r
  | step {a b r} (u v : V) (hu : u=a ∨ G.Adj a u) (hv : v=b ∨ G.Adj b v)
      (h : ∀ z, z=r ∨ G.Adj r z → op606TwoMobileWin G guards u v z) :
      op606TwoMobileWin G guards a b r

namespace Op606Chambers

def row : Fin 23 → ℕ := ![8126594,8126469,8126474,8126484,8126504,80,160,65,5771776,3409152,6818304,5510144,2885888,5914624,3448832,6897664,5668864,2957312,219679,177439,92959,185887,109855]

def graph : SimpleGraph (Fin 23) where
  Adj x y := (row x).testBit y.val = true
  symm := ⟨by decide⟩
  loopless := ⟨by decide⟩

instance : DecidableRel graph.Adj := fun x y =>
  inferInstanceAs (Decidable ((row x).testBit y.val = true))

def site (j : Fin 8) : Fin 23 := ⟨j.val,by omega⟩

def hole : SimpleGraph.cycleGraph 8 ↪g graph where
  toFun := site
  inj' := fun _ _ h => Fin.ext (congrArg (fun v : Fin 23 => v.val) h)
  map_rel_iff' := by decide

def rowRank : Fin 23 → ℕ := ![0,1,2,2,2,3,2,1,2,2,2,2,2,2,2,2,2,2,1,1,1,1,1]

theorem conn : graph.Connected := by
  have layer : ∀ x : Fin 23, x.val≠0 → ∃ y, graph.Adj y x ∧ ((rowRank y) < (rowRank x)) := by decide
  have root (x : Fin 23) : graph.Reachable 0 x := by
    induction hn : rowRank x using Nat.strong_induction_on generalizing x with
    | h n ih =>
      by_cases h : x=0
      · subst x; exact SimpleGraph.Reachable.rfl
      · obtain ⟨y,e,lt⟩ := layer x (fun h0 => h (Fin.ext h0))
        exact (ih _ (hn ▸ lt) y rfl).trans e.reachable
  exact ⟨fun x y => (root x).symm.trans (root y)⟩

def dead {n : ℕ} (G : SimpleGraph (Fin n)) [DecidableRel G.Adj] :
    ℕ → Fin n → List (Fin n) → Bool
  | 0, _, _ => false
  | m+1, x, allowed => allowed.all fun y =>
      if G.Adj x y then dead G m y (allowed.filter fun z => decide (z≠x ∧ ¬G.Adj x z)) else true

theorem no_path_of_dead {n k : ℕ} (G : SimpleGraph (Fin n)) [DecidableRel G.Adj] (hk : 0<k)
    (h : ∀ x, dead G (k-1) x (List.finRange n) = true) : IsPkFree G k := by
  rintro ⟨f⟩
  have miss (m : ℕ) (j : Fin k) (len : j.val+m+1=k) (L : List (Fin n))
      (ok : ∀ i : Fin k, j.val < i.val → f i ∈ L) : dead G m (f j) L ≠ true := by
    induction m generalizing j L with
    | zero => simp [dead]
    | succ m ih =>
      intro good
      let y : Fin k := ⟨j.val+1,by omega⟩
      have edge : G.Adj (f j) (f y) := f.map_rel_iff.mpr (SimpleGraph.pathGraph_adj.mpr (.inl rfl))
      have cont := List.all_eq_true.mp good (f y) (ok y (by dsimp [y]; omega))
      simp only [if_pos edge] at cont
      apply ih y (by dsimp [y]; omega) _ _ cont
      intro i hi
      have sep : j.val+1 < i.val := hi
      have diff : f i ≠ f j := fun hh => by
        have h' := congrArg Fin.val (f.injective hh)
        omega
      have non : ¬G.Adj (f j) (f i) := fun e => by
        have h' := SimpleGraph.pathGraph_adj.mp (f.map_rel_iff.mp e)
        omega
      exact List.mem_filter.mpr ⟨ok i (by omega),decide_eq_true ⟨diff,non⟩⟩
  let j : Fin k := ⟨0,hk⟩
  exact miss (k-1) j (by dsimp [j]; omega) _ (by simp) (h _)

theorem no8 : IsPkFree graph 8 := by
  apply no_path_of_dead _ (by decide)
  decide

def avoid (x r : Fin 23) : Prop := x≠r ∧ ¬graph.Adj x r
instance (x r : Fin 23) : Decidable (avoid x r) := by unfold avoid; infer_instance

theorem escape (a b r : Fin 23) (hr : 8≤r.val) (ha : avoid a r) (hb : avoid b r) :
    ¬op606TwoMobileWin graph {v | 5≤v.val ∧ v.val<8} a b r := by
  have safeGuard : ∀ (x r : Fin 23), 5≤x.val → x.val<8 → 8≤r.val → avoid x r := by decide
  have reply : ∀ (r x y : Fin 23), 8≤r.val → x≠r → y≠r →
      ∃ z, (z=r ∨ graph.Adj r z) ∧ 8≤z.val ∧ avoid x z ∧ avoid y z := by decide
  intro win
  induction win with
  | catchNow h =>
    rcases h with ⟨v,hv,cap⟩|h|h|h|h
    · exact cap.elim (safeGuard v _ hv.1 hv.2 hr).1 (safeGuard v _ hv.1 hv.2 hr).2
    · exact ha.1 h
    · exact ha.2 h
    · exact hb.1 h
    · exact hb.2 h
  | @step a b r x y hx hy _ ih =>
    have ne (c u : Fin 23) (h : avoid c r) (move : u=c ∨ graph.Adj c u) : u≠r := by
      rintro rfl
      exact move.elim (fun e => h.1 e.symm) h.2
    obtain ⟨z,hz,hl,hx',hy'⟩ := reply r x y hr (ne _ _ ha hx) (ne _ _ hb hy)
    exact ih z hz hl hx' hy'

theorem openWin : CopsCanWinFrom graph 5 ![site 3,site 4,site 5,site 6,site 7] 8 := by
  let C : Fin 5 → Fin 23 := ![site 3,site 4,site 5,site 6,site 7]
  let D : Fin 5 → Fin 23 := ![18,19,4,6,7]
  have mv : ∀ i, D i=C i ∨ graph.Adj (C i) (D i) := by decide
  have cov : ∀ r, r=8 ∨ graph.Adj 8 r → ∃ i, D i=r ∨ graph.Adj (D i) r := by decide
  apply CopsCanWinFrom.step _ _ D mv
  intro r h
  obtain ⟨i,hi⟩ := cov r h
  apply CopsCanWinFrom.step_capture _ _ (Function.update D i r)
  · intro j
    by_cases hj : j=i
    · subst j; simpa [eq_comm] using hi
    · exact .inl (Function.update_of_ne hj _ _)
  · exact ⟨i,Function.update_self ..⟩

end Op606Chambers

theorem pk_free_hole_two_mobile_fixed_block_obstruction :
    ∃ (G : SimpleGraph (Fin 23)) (_ : G.Connected) (_ : IsPkFree G 8)
      (f : SimpleGraph.cycleGraph 8 ↪g G) (r : Fin 23),
      (∀ i, r≠f i ∧ ¬G.Adj r (f i)) ∧
      (∀ i j, ¬op606TwoMobileWin G {v | ∃ h : Fin 8, 5≤h.val ∧ v=f h} (f i) (f j) r) ∧
      CopsCanWinFrom G 5 ![f 3,f 4,f 5,f 6,f 7] r := by
  refine ⟨Op606Chambers.graph,Op606Chambers.conn,Op606Chambers.no8,Op606Chambers.hole,8,?_,?_,Op606Chambers.openWin⟩
  · exact (by decide : ∀ i, (8 : Fin 23) ≠ Op606Chambers.site i ∧ ¬Op606Chambers.graph.Adj 8 (Op606Chambers.site i))
  · have sets : {v | ∃ h : Fin 8, 5≤h.val ∧ v=Op606Chambers.hole h} =
        {v : Fin 23 | 5≤v.val ∧ v.val<8} := by
      ext x
      exact (by decide : ∀ x : Fin 23, (∃ h : Fin 8, 5≤h.val ∧ x=Op606Chambers.hole h) ↔ 5≤x.val ∧ x.val<8) x
    have far : ∀ j, Op606Chambers.avoid (Op606Chambers.site j) 8 := by decide
    rw [sets]
    exact fun i j => Op606Chambers.escape _ _ 8 (by decide) (far i) (far j)
