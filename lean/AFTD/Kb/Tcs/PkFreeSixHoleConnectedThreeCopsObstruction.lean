import AFTD.Prelude
import AFTD.Kb.Tcs.PkFreeHoleTwoStationaryGuardsObstruction
import AFTD.Kb.Tcs.CopsCanWinFrom
import AFTD.Kb.Tcs.IsPkFree
import AFTD.Kb.Tcs.Vertices

/-!
# pk_free_six_hole_connected_three_cops_obstruction

Topic: graphs   Node: 3797adea87be

Provenance: helper lemma. OP-606, arXiv:2610.36290, Conjecture 1.1.

On a connected fourteen-vertex graph without an induced six-vertex path, three cops on three consecutive sites of an induced six-cycle can capture a robber from a singleton far component. If the occupied sites must stay connected on every noncapturing move, the same robber can evade indefinitely. Coincident cops and simultaneous rearrangements are allowed.
-/

/-- Every noncapturing move keeps the occupied vertices connected. For three
    cops this means one occupied site touches or equals both others. -/
inductive op606ConnectedThreeWin {V : Type*} (G : SimpleGraph V) : (Fin 3 → V) → V → Prop where
  | catchNow (C r) (h : ∃ i, C i=r ∨ G.Adj (C i) r) : op606ConnectedThreeWin G C r
  | step (C r D) (move : ∀ i, D i=C i ∨ G.Adj (C i) (D i))
      (connected : ∃ i, ∀ j, D i=D j ∨ G.Adj (D i) (D j))
      (wins : ∀ z, z=r ∨ G.Adj r z → op606ConnectedThreeWin G D z) : op606ConnectedThreeWin G C r

namespace Op606Connected

abbrev G := Op606Mobile.graph
abbrev V := Fin 14

def far (r x : V) := x≠r ∧ ¬G.Adj x r ∧ ¬(6≤r.val ∧ x.val=r.val^^^1)
instance (r x : V) : Decidable (far r x) := by unfold far; infer_instance

def avoid (r x : V) := x≠r ∧ ¬(6≤r.val ∧ x.val=r.val^^^1)
instance (r x : V) : Decidable (avoid r x) := by unfold avoid; infer_instance

def near (x y : V) := x=y ∨ G.Adj x y
instance (x y : V) : Decidable (near x y) := by unfold near; infer_instance

theorem hop : ∀ r x y : V, far r x → (y=x ∨ G.Adj x y) → avoid r y := by decide

set_option maxRecDepth 8000 in
set_option maxHeartbeats 3500000 in
theorem reply (r x y z : V) (h : near x y ∧ near x z ∨ near y x ∧ near y z ∨ near z x ∧ near z y)
    (hx : avoid r x) (hy : avoid r y) (hz : avoid r z) :
    ∃ w, (w=r ∨ G.Adj r w) ∧ far w x ∧ far w y ∧ far w z := by
  revert x y z
  fin_cases r <;> decide

theorem escapes (C : Fin 3 → V) (r : V) (safe : ∀ i, far r (C i)) : ¬op606ConnectedThreeWin G C r := by
  intro win
  induction win with
  | catchNow C r h =>
    obtain ⟨i,hi⟩:=h
    exact hi.elim (safe i).1 (safe i).2.1
  | step C r D legal connected _ ih =>
    obtain ⟨i,hi⟩:=connected
    have shape : near (D 0) (D 1) ∧ near (D 0) (D 2) ∨
        near (D 1) (D 0) ∧ near (D 1) (D 2) ∨ near (D 2) (D 0) ∧ near (D 2) (D 1) := by
      fin_cases i
      · exact .inl ⟨hi 1,hi 2⟩
      · exact .inr (.inl ⟨hi 0,hi 2⟩)
      · exact .inr (.inr ⟨hi 0,hi 1⟩)
    have miss j:=hop r (C j) (D j) (safe j) (legal j)
    obtain ⟨w,move,h₀,h₁,h₂⟩:=reply r _ _ _ shape (miss 0) (miss 1) (miss 2)
    apply ih w move
    intro j; fin_cases j <;> assumption

end Op606Connected

theorem pk_free_six_hole_connected_three_cops_obstruction :
    ∃ (G : SimpleGraph (Fin 14)) (_ : G.Connected) (_ : IsPkFree G 6)
      (f : SimpleGraph.cycleGraph 6 ↪g G) (r : Fin 14),
      (∀ i, r≠f i ∧ ¬G.Adj r (f i)) ∧ (∀ z, G.Adj r z → ∃ i, G.Adj z (f i)) ∧
      ¬op606ConnectedThreeWin G ![f 3,f 4,f 5] r ∧ CopsCanWinFrom G 3 ![f 3,f 4,f 5] r := by
  refine ⟨Op606Mobile.graph,Op606Mobile.connected,Op606Mobile.no_path,Op606Mobile.hole,12,?_,?_,?_,Op606Mobile.three⟩
  · decide
  · decide
  · apply Op606Connected.escapes
    decide
