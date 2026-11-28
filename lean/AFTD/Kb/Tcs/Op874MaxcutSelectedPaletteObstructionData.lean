import AFTD.Prelude
import AFTD.Kb.Tcs.Order
import AFTD.Kb.GameTheoryEconomics.ArenaReachableTrans

/-!
# op874_maxcut_selected_palette_obstruction_data

Topic: graphs   Node: 0146ac350d9a

Provenance: helper lemma. Palette-selection counterexample for OP-874, following the local-state criterion in https://arxiv.org/abs/2610.41950, Section 2.

The displayed fourteen-vertex graph is simple, connected, cubic and bridgeless, its specified seven edges form a perfect matching, its bit vector is a globally maximum matching-constant cut of value ten, and neither of the two displayed factor cycles contains three consecutive same-bit edges.
-/

def in1281_L : Fin 21 → Fin 14 := ![0,0,0,1,1,2,2,2,3,4,4,4,5,6,7,8,8,9,10,11,12]
def in1281_R : Fin 21 → Fin 14 := ![1,3,6,8,9,3,7,10,5,5,6,10,13,7,11,9,12,12,11,13,13]
def in1281_ends : Fin 21 → Sym2 (Fin 14) := fun e => s(in1281_L e, in1281_R e)
def in1281_G : SimpleGraph (Fin 14) := SimpleGraph.fromEdgeSet (Set.range in1281_ends)
def in1281_adjB (a b : Fin 14) : Bool :=
  (List.finRange 21).any fun e => (in1281_L e == a && in1281_R e == b) || (in1281_L e == b && in1281_R e == a)

theorem in1281_hadj (a b : Fin 14) : in1281_G.Adj a b ↔ in1281_adjB a b = true := by
  simp only [in1281_G, SimpleGraph.fromEdgeSet_adj, Set.mem_range, in1281_ends, Sym2.eq_iff]
  revert a b
  decide

theorem in1281_gadj (a b : Fin 14) (h : in1281_adjB a b = true) : in1281_G.Adj a b :=
  (in1281_hadj a b).2 h

theorem in1281_dadj (i : Fin 21) (a b : Fin 14) (h : in1281_adjB a b = true)
    (h2 : decide (s(a, b) = s(in1281_L i, in1281_R i)) = false) :
    (in1281_G.deleteEdges {s(in1281_L i, in1281_R i)}).Adj a b := by
  rw [SimpleGraph.deleteEdges_adj]
  refine ⟨in1281_gadj a b h, ?_⟩
  rw [Set.mem_singleton_iff]
  exact of_decide_eq_false h2

theorem in1281_reach0 : ∀ v : Fin 14, in1281_G.Reachable 0 v := by
  intro v
  fin_cases v
  · exact SimpleGraph.Reachable.refl _
  · exact (in1281_gadj 0 1 (by decide)).reachable
  · exact ((in1281_gadj 0 3 (by decide)).reachable).trans (in1281_gadj 3 2 (by decide)).reachable
  · exact (in1281_gadj 0 3 (by decide)).reachable
  · exact ((in1281_gadj 0 6 (by decide)).reachable).trans (in1281_gadj 6 4 (by decide)).reachable
  · exact ((in1281_gadj 0 3 (by decide)).reachable).trans (in1281_gadj 3 5 (by decide)).reachable
  · exact (in1281_gadj 0 6 (by decide)).reachable
  · exact ((in1281_gadj 0 6 (by decide)).reachable).trans (in1281_gadj 6 7 (by decide)).reachable
  · exact ((in1281_gadj 0 1 (by decide)).reachable).trans (in1281_gadj 1 8 (by decide)).reachable
  · exact ((in1281_gadj 0 1 (by decide)).reachable).trans (in1281_gadj 1 9 (by decide)).reachable
  · exact (((in1281_gadj 0 3 (by decide)).reachable).trans (in1281_gadj 3 2 (by decide)).reachable).trans (in1281_gadj 2 10 (by decide)).reachable
  · exact (((in1281_gadj 0 6 (by decide)).reachable).trans (in1281_gadj 6 7 (by decide)).reachable).trans (in1281_gadj 7 11 (by decide)).reachable
  · exact (((in1281_gadj 0 1 (by decide)).reachable).trans (in1281_gadj 1 8 (by decide)).reachable).trans (in1281_gadj 8 12 (by decide)).reachable
  · exact (((in1281_gadj 0 3 (by decide)).reachable).trans (in1281_gadj 3 5 (by decide)).reachable).trans (in1281_gadj 5 13 (by decide)).reachable

theorem in1281_det : ∀ i : Fin 21,
    (in1281_G.deleteEdges {s(in1281_L i, in1281_R i)}).Reachable (in1281_L i) (in1281_R i) := by
  intro i
  fin_cases i
  · exact ((((((in1281_dadj 0 0 3 (by decide) (by decide)).reachable).trans (in1281_dadj 0 3 5 (by decide) (by decide)).reachable).trans (in1281_dadj 0 5 13 (by decide) (by decide)).reachable).trans (in1281_dadj 0 13 12 (by decide) (by decide)).reachable).trans (in1281_dadj 0 12 8 (by decide) (by decide)).reachable).trans (in1281_dadj 0 8 1 (by decide) (by decide)).reachable
  · exact ((((in1281_dadj 1 0 6 (by decide) (by decide)).reachable).trans (in1281_dadj 1 6 4 (by decide) (by decide)).reachable).trans (in1281_dadj 1 4 5 (by decide) (by decide)).reachable).trans (in1281_dadj 1 5 3 (by decide) (by decide)).reachable
  · exact ((((in1281_dadj 2 0 3 (by decide) (by decide)).reachable).trans (in1281_dadj 2 3 2 (by decide) (by decide)).reachable).trans (in1281_dadj 2 2 7 (by decide) (by decide)).reachable).trans (in1281_dadj 2 7 6 (by decide) (by decide)).reachable
  · exact ((in1281_dadj 3 1 9 (by decide) (by decide)).reachable).trans (in1281_dadj 3 9 8 (by decide) (by decide)).reachable
  · exact ((in1281_dadj 4 1 8 (by decide) (by decide)).reachable).trans (in1281_dadj 4 8 9 (by decide) (by decide)).reachable
  · exact ((((in1281_dadj 5 2 7 (by decide) (by decide)).reachable).trans (in1281_dadj 5 7 6 (by decide) (by decide)).reachable).trans (in1281_dadj 5 6 0 (by decide) (by decide)).reachable).trans (in1281_dadj 5 0 3 (by decide) (by decide)).reachable
  · exact (((in1281_dadj 6 2 10 (by decide) (by decide)).reachable).trans (in1281_dadj 6 10 11 (by decide) (by decide)).reachable).trans (in1281_dadj 6 11 7 (by decide) (by decide)).reachable
  · exact (((in1281_dadj 7 2 7 (by decide) (by decide)).reachable).trans (in1281_dadj 7 7 11 (by decide) (by decide)).reachable).trans (in1281_dadj 7 11 10 (by decide) (by decide)).reachable
  · exact ((((in1281_dadj 8 3 0 (by decide) (by decide)).reachable).trans (in1281_dadj 8 0 6 (by decide) (by decide)).reachable).trans (in1281_dadj 8 6 4 (by decide) (by decide)).reachable).trans (in1281_dadj 8 4 5 (by decide) (by decide)).reachable
  · exact ((((in1281_dadj 9 4 6 (by decide) (by decide)).reachable).trans (in1281_dadj 9 6 0 (by decide) (by decide)).reachable).trans (in1281_dadj 9 0 3 (by decide) (by decide)).reachable).trans (in1281_dadj 9 3 5 (by decide) (by decide)).reachable
  · exact ((((in1281_dadj 10 4 5 (by decide) (by decide)).reachable).trans (in1281_dadj 10 5 3 (by decide) (by decide)).reachable).trans (in1281_dadj 10 3 0 (by decide) (by decide)).reachable).trans (in1281_dadj 10 0 6 (by decide) (by decide)).reachable
  · exact ((((in1281_dadj 11 4 5 (by decide) (by decide)).reachable).trans (in1281_dadj 11 5 3 (by decide) (by decide)).reachable).trans (in1281_dadj 11 3 2 (by decide) (by decide)).reachable).trans (in1281_dadj 11 2 10 (by decide) (by decide)).reachable
  · exact ((((in1281_dadj 12 5 4 (by decide) (by decide)).reachable).trans (in1281_dadj 12 4 10 (by decide) (by decide)).reachable).trans (in1281_dadj 12 10 11 (by decide) (by decide)).reachable).trans (in1281_dadj 12 11 13 (by decide) (by decide)).reachable
  · exact ((((in1281_dadj 13 6 0 (by decide) (by decide)).reachable).trans (in1281_dadj 13 0 3 (by decide) (by decide)).reachable).trans (in1281_dadj 13 3 2 (by decide) (by decide)).reachable).trans (in1281_dadj 13 2 7 (by decide) (by decide)).reachable
  · exact (((in1281_dadj 14 7 2 (by decide) (by decide)).reachable).trans (in1281_dadj 14 2 10 (by decide) (by decide)).reachable).trans (in1281_dadj 14 10 11 (by decide) (by decide)).reachable
  · exact ((in1281_dadj 15 8 1 (by decide) (by decide)).reachable).trans (in1281_dadj 15 1 9 (by decide) (by decide)).reachable
  · exact ((in1281_dadj 16 8 9 (by decide) (by decide)).reachable).trans (in1281_dadj 16 9 12 (by decide) (by decide)).reachable
  · exact ((in1281_dadj 17 9 8 (by decide) (by decide)).reachable).trans (in1281_dadj 17 8 12 (by decide) (by decide)).reachable
  · exact (((in1281_dadj 18 10 2 (by decide) (by decide)).reachable).trans (in1281_dadj 18 2 7 (by decide) (by decide)).reachable).trans (in1281_dadj 18 7 11 (by decide) (by decide)).reachable
  · exact ((((in1281_dadj 19 11 10 (by decide) (by decide)).reachable).trans (in1281_dadj 19 10 4 (by decide) (by decide)).reachable).trans (in1281_dadj 19 4 5 (by decide) (by decide)).reachable).trans (in1281_dadj 19 5 13 (by decide) (by decide)).reachable
  · exact ((((((in1281_dadj 20 12 8 (by decide) (by decide)).reachable).trans (in1281_dadj 20 8 1 (by decide) (by decide)).reachable).trans (in1281_dadj 20 1 0 (by decide) (by decide)).reachable).trans (in1281_dadj 20 0 3 (by decide) (by decide)).reachable).trans (in1281_dadj 20 3 5 (by decide) (by decide)).reachable).trans (in1281_dadj 20 5 13 (by decide) (by decide)).reachable

theorem in1281_conn : in1281_G.Connected := by
  refine SimpleGraph.Connected.mk (fun u v => ?_)
  exact (in1281_reach0 u).symm.trans (in1281_reach0 v)

theorem in1281_reg {inst : ∀ v, Fintype (in1281_G.neighborSet v)} :
    in1281_G.IsRegularOfDegree 3 := by
  intro v
  rw [← SimpleGraph.card_neighborSet_eq_degree, Set.fintypeCard_eq_ncard]
  have hN : in1281_G.neighborSet v = ↑(Finset.univ.filter fun w => in1281_adjB v w = true) := by
    ext w; simp [SimpleGraph.mem_neighborSet, in1281_hadj]
  rw [hN, Set.ncard_coe_finset]
  clear hN
  revert v
  decide

theorem in1281_nobridge : ∀ e, ¬ in1281_G.IsBridge e := by
  intro e
  induction e using Sym2.ind with
  | h u v =>
    rw [SimpleGraph.isBridge_iff, not_not]
    by_cases hadj : in1281_G.Adj u v
    · have hex : ∀ u v : Fin 14, in1281_adjB u v = true →
          ∃ i : Fin 21, (in1281_L i = u ∧ in1281_R i = v) ∨ (in1281_L i = v ∧ in1281_R i = u) := by
        decide
      obtain ⟨i, ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩⟩ := hex u v ((in1281_hadj u v).1 hadj)
      · exact in1281_det i
      · rw [Sym2.eq_swap]; exact (in1281_det i).symm
    · have hd : in1281_G.deleteEdges {s(u, v)} = in1281_G := by
        rw [SimpleGraph.deleteEdges_eq_self, Set.disjoint_singleton_right, SimpleGraph.mem_edgeSet]
        exact hadj
      rw [hd]
      exact in1281_conn.preconnected u v

theorem op874_maxcut_selected_palette_obstruction_data :
    let L : Fin 21 → Fin 14 := ![0,0,0,1,1,2,2,2,3,4,4,4,5,6,7,8,8,9,10,11,12]
    let R : Fin 21 → Fin 14 := ![1,3,6,8,9,3,7,10,5,5,6,10,13,7,11,9,12,12,11,13,13]
    let ends : Fin 21 → Sym2 (Fin 14) := fun e => s(L e,R e)
    let G := SimpleGraph.fromEdgeSet (Set.range ends)
    letI : DecidableRel G.Adj := Classical.decRel _
    let M : Finset (Fin 21) := {0,5,9,13,15,18,20}
    let pair : Fin 14 → Fin 7 := ![0,0,1,1,2,2,3,3,4,4,5,5,6,6]
    let q : Fin 7 → Bool := ![false,true,true,true,true,false,false]
    let score : (Fin 7 → Bool) → ℕ := fun t =>
      Finset.univ.sum (fun e : Fin 21 => if e ∉ M ∧ t (pair (L e)) ≠ t (pair (R e)) then 1 else 0)
    let A : Fin 10 → Fin 14 := ![11,7,2,10,4,6,0,3,5,13]
    let B : Fin 4 → Fin 14 := ![8,1,9,12]
    G.Connected ∧ G.IsRegularOfDegree 3 ∧ (∀ e, ¬ G.IsBridge e) ∧
    (∀ v, ∃! e : Fin 21, e ∈ M ∧ v ∈ ends e) ∧
    score q = 10 ∧ (∀ t : Fin 7 → Bool, score t ≤ 10) ∧
    (∀ i : Fin 10, ¬ (∀ j : Fin 4, q (pair (A (i + Fin.ofNat 10 j.val))) = q (pair (A i)))) ∧
    (∀ i : Fin 4, ¬ (∀ j : Fin 4, q (pair (B (i + j))) = q (pair (B i)))) := by
  intro L R ends G M pair q score A B
  refine ⟨in1281_conn, in1281_reg, in1281_nobridge, ?_, ?_, ?_, ?_, ?_⟩
  · have hcard : ∀ v : Fin 14, (Finset.univ.filter fun e : Fin 21 =>
        e ∈ ({0,5,9,13,15,18,20} : Finset (Fin 21)) ∧ v ∈ in1281_ends e).card = 1 := by
      decide +kernel
    intro v
    obtain ⟨a, ha⟩ := Finset.card_eq_one.1 (hcard v)
    have hmem : ∀ y, y ∈ (Finset.univ.filter fun e : Fin 21 =>
        e ∈ ({0,5,9,13,15,18,20} : Finset (Fin 21)) ∧ v ∈ in1281_ends e) ↔ y = a := by
      intro y; rw [ha, Finset.mem_singleton]
    refine ⟨a, ?_, fun y hy => (hmem y).1 ?_⟩
    · have := (hmem a).2 rfl
      rw [Finset.mem_filter] at this
      exact this.2
    · rw [Finset.mem_filter]; exact ⟨Finset.mem_univ _, hy⟩
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
