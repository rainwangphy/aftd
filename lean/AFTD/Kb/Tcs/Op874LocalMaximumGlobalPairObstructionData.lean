import AFTD.Prelude
import AFTD.Kb.GameTheoryEconomics.ArenaReachableTrans
import AFTD.Kb.Tcs.Vertices
import AFTD.Kb.Tcs.Order

/-!
# op874_local_maximum_global_pair_obstruction_data

Topic: graphs   Node: 9b88f6cb997e

Provenance: helper lemma. Fixed-cut local-state obstruction for OP-874, https://arxiv.org/abs/2610.41950, Section 2.

The displayed graph is simple, connected, cubic and bridgeless; its displayed matching cut has size eight, is locally maximal, and is not globally maximum because a cut of size twelve exists.
-/

def in1334_L : Fin 18 → Fin 12 := ![0,0,0,1,1,2,2,4,4,4,5,5,6,8,8,8,9,10]
def in1334_R : Fin 18 → Fin 12 := ![1,3,11,2,3,3,7,5,6,7,6,9,7,9,10,11,10,11]
def in1334_ends : Fin 18 → Sym2 (Fin 12) := fun e => s(in1334_L e, in1334_R e)
def in1334_G : SimpleGraph (Fin 12) := SimpleGraph.fromEdgeSet (Set.range in1334_ends)
def in1334_adjB (a b : Fin 12) : Bool :=
  (List.finRange 18).any fun e => (in1334_L e == a && in1334_R e == b) || (in1334_L e == b && in1334_R e == a)

theorem in1334_hadj (a b : Fin 12) : in1334_G.Adj a b ↔ in1334_adjB a b = true := by
  simp only [in1334_G, SimpleGraph.fromEdgeSet_adj, Set.mem_range, in1334_ends, Sym2.eq_iff]
  revert a b
  decide

theorem in1334_gadj (a b : Fin 12) (h : in1334_adjB a b = true) : in1334_G.Adj a b :=
  (in1334_hadj a b).2 h

theorem in1334_dadj (i : Fin 18) (a b : Fin 12) (h : in1334_adjB a b = true)
    (h2 : decide (s(a, b) = s(in1334_L i, in1334_R i)) = false) :
    (in1334_G.deleteEdges {s(in1334_L i, in1334_R i)}).Adj a b := by
  rw [SimpleGraph.deleteEdges_adj]
  refine ⟨in1334_gadj a b h, ?_⟩
  rw [Set.mem_singleton_iff]
  exact of_decide_eq_false h2

theorem in1334_reach0 : ∀ v : Fin 12, in1334_G.Reachable 0 v := by
  intro v
  fin_cases v
  · exact SimpleGraph.Reachable.refl _
  · exact (in1334_gadj 0 1 (by decide)).reachable
  · exact ((in1334_gadj 0 1 (by decide)).reachable).trans (in1334_gadj 1 2 (by decide)).reachable
  · exact (in1334_gadj 0 3 (by decide)).reachable
  · exact ((((in1334_gadj 0 1 (by decide)).reachable).trans (in1334_gadj 1 2 (by decide)).reachable).trans (in1334_gadj 2 7 (by decide)).reachable).trans (in1334_gadj 7 4 (by decide)).reachable
  · exact ((((in1334_gadj 0 11 (by decide)).reachable).trans (in1334_gadj 11 8 (by decide)).reachable).trans (in1334_gadj 8 9 (by decide)).reachable).trans (in1334_gadj 9 5 (by decide)).reachable
  · exact ((((in1334_gadj 0 1 (by decide)).reachable).trans (in1334_gadj 1 2 (by decide)).reachable).trans (in1334_gadj 2 7 (by decide)).reachable).trans (in1334_gadj 7 6 (by decide)).reachable
  · exact (((in1334_gadj 0 1 (by decide)).reachable).trans (in1334_gadj 1 2 (by decide)).reachable).trans (in1334_gadj 2 7 (by decide)).reachable
  · exact ((in1334_gadj 0 11 (by decide)).reachable).trans (in1334_gadj 11 8 (by decide)).reachable
  · exact (((in1334_gadj 0 11 (by decide)).reachable).trans (in1334_gadj 11 8 (by decide)).reachable).trans (in1334_gadj 8 9 (by decide)).reachable
  · exact ((in1334_gadj 0 11 (by decide)).reachable).trans (in1334_gadj 11 10 (by decide)).reachable
  · exact (in1334_gadj 0 11 (by decide)).reachable

theorem in1334_det : ∀ i : Fin 18,
    (in1334_G.deleteEdges {s(in1334_L i, in1334_R i)}).Reachable (in1334_L i) (in1334_R i) := by
  intro i
  fin_cases i
  · exact ((in1334_dadj 0 0 3 (by decide) (by decide)).reachable).trans (in1334_dadj 0 3 1 (by decide) (by decide)).reachable
  · exact ((in1334_dadj 1 0 1 (by decide) (by decide)).reachable).trans (in1334_dadj 1 1 3 (by decide) (by decide)).reachable
  · exact ((((((((in1334_dadj 2 0 1 (by decide) (by decide)).reachable).trans (in1334_dadj 2 1 2 (by decide) (by decide)).reachable).trans (in1334_dadj 2 2 7 (by decide) (by decide)).reachable).trans (in1334_dadj 2 7 4 (by decide) (by decide)).reachable).trans (in1334_dadj 2 4 5 (by decide) (by decide)).reachable).trans (in1334_dadj 2 5 9 (by decide) (by decide)).reachable).trans (in1334_dadj 2 9 8 (by decide) (by decide)).reachable).trans (in1334_dadj 2 8 11 (by decide) (by decide)).reachable
  · exact ((in1334_dadj 3 1 3 (by decide) (by decide)).reachable).trans (in1334_dadj 3 3 2 (by decide) (by decide)).reachable
  · exact ((in1334_dadj 4 1 0 (by decide) (by decide)).reachable).trans (in1334_dadj 4 0 3 (by decide) (by decide)).reachable
  · exact ((in1334_dadj 5 2 1 (by decide) (by decide)).reachable).trans (in1334_dadj 5 1 3 (by decide) (by decide)).reachable
  · exact ((((((((in1334_dadj 6 2 1 (by decide) (by decide)).reachable).trans (in1334_dadj 6 1 0 (by decide) (by decide)).reachable).trans (in1334_dadj 6 0 11 (by decide) (by decide)).reachable).trans (in1334_dadj 6 11 8 (by decide) (by decide)).reachable).trans (in1334_dadj 6 8 9 (by decide) (by decide)).reachable).trans (in1334_dadj 6 9 5 (by decide) (by decide)).reachable).trans (in1334_dadj 6 5 4 (by decide) (by decide)).reachable).trans (in1334_dadj 6 4 7 (by decide) (by decide)).reachable
  · exact ((in1334_dadj 7 4 6 (by decide) (by decide)).reachable).trans (in1334_dadj 7 6 5 (by decide) (by decide)).reachable
  · exact ((in1334_dadj 8 4 5 (by decide) (by decide)).reachable).trans (in1334_dadj 8 5 6 (by decide) (by decide)).reachable
  · exact ((in1334_dadj 9 4 6 (by decide) (by decide)).reachable).trans (in1334_dadj 9 6 7 (by decide) (by decide)).reachable
  · exact ((in1334_dadj 10 5 4 (by decide) (by decide)).reachable).trans (in1334_dadj 10 4 6 (by decide) (by decide)).reachable
  · exact ((((((((in1334_dadj 11 5 4 (by decide) (by decide)).reachable).trans (in1334_dadj 11 4 7 (by decide) (by decide)).reachable).trans (in1334_dadj 11 7 2 (by decide) (by decide)).reachable).trans (in1334_dadj 11 2 1 (by decide) (by decide)).reachable).trans (in1334_dadj 11 1 0 (by decide) (by decide)).reachable).trans (in1334_dadj 11 0 11 (by decide) (by decide)).reachable).trans (in1334_dadj 11 11 8 (by decide) (by decide)).reachable).trans (in1334_dadj 11 8 9 (by decide) (by decide)).reachable
  · exact ((in1334_dadj 12 6 4 (by decide) (by decide)).reachable).trans (in1334_dadj 12 4 7 (by decide) (by decide)).reachable
  · exact ((in1334_dadj 13 8 10 (by decide) (by decide)).reachable).trans (in1334_dadj 13 10 9 (by decide) (by decide)).reachable
  · exact ((in1334_dadj 14 8 9 (by decide) (by decide)).reachable).trans (in1334_dadj 14 9 10 (by decide) (by decide)).reachable
  · exact ((in1334_dadj 15 8 10 (by decide) (by decide)).reachable).trans (in1334_dadj 15 10 11 (by decide) (by decide)).reachable
  · exact ((in1334_dadj 16 9 8 (by decide) (by decide)).reachable).trans (in1334_dadj 16 8 10 (by decide) (by decide)).reachable
  · exact ((in1334_dadj 17 10 8 (by decide) (by decide)).reachable).trans (in1334_dadj 17 8 11 (by decide) (by decide)).reachable

theorem in1334_conn : in1334_G.Connected := by
  refine SimpleGraph.Connected.mk (fun u v => ?_)
  exact (in1334_reach0 u).symm.trans (in1334_reach0 v)

theorem in1334_reg {inst : ∀ v, Fintype (in1334_G.neighborSet v)} :
    in1334_G.IsRegularOfDegree 3 := by
  intro v
  rw [← SimpleGraph.card_neighborSet_eq_degree, Set.fintypeCard_eq_ncard]
  have hN : in1334_G.neighborSet v = ↑(Finset.univ.filter fun w => in1334_adjB v w = true) := by
    ext w; simp [SimpleGraph.mem_neighborSet, in1334_hadj]
  rw [hN, Set.ncard_coe_finset]
  clear hN
  revert v
  decide

theorem in1334_nobridge : ∀ e, ¬ in1334_G.IsBridge e := by
  intro e
  induction e using Sym2.ind with
  | h u v =>
    rw [SimpleGraph.isBridge_iff, not_not]
    by_cases hadj : in1334_G.Adj u v
    · have hex : ∀ u v : Fin 12, in1334_adjB u v = true →
          ∃ i : Fin 18, (in1334_L i = u ∧ in1334_R i = v) ∨ (in1334_L i = v ∧ in1334_R i = u) := by
        decide
      obtain ⟨i, ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩⟩ := hex u v ((in1334_hadj u v).1 hadj)
      · exact in1334_det i
      · rw [Sym2.eq_swap]; exact (in1334_det i).symm
    · have hd : in1334_G.deleteEdges {s(u, v)} = in1334_G := by
        rw [SimpleGraph.deleteEdges_eq_self, Set.disjoint_singleton_right, SimpleGraph.mem_edgeSet]
        exact hadj
      rw [hd]
      exact in1334_conn.preconnected u v

theorem op874_local_maximum_global_pair_obstruction_data :
    let L : Fin 18 → Fin 12 := ![0,0,0,1,1,2,2,4,4,4,5,5,6,8,8,8,9,10]
    let R : Fin 18 → Fin 12 := ![1,3,11,2,3,3,7,5,6,7,6,9,7,9,10,11,10,11]
    let ends : Fin 18 → Sym2 (Fin 12) := fun e => s(L e,R e)
    let G := SimpleGraph.fromEdgeSet (Set.range ends)
    letI : DecidableRel G.Adj := Classical.decRel _
    let M : Finset (Fin 18) := {2,4,6,8,11,14}
    let pair : Fin 12 → Fin 6 := ![4,5,0,5,1,3,1,0,2,3,2,4]
    let q : Fin 6 → Bool := ![true,false,true,true,false,true]
    let score : (Fin 6 → Bool) → ℕ := fun t =>
      Finset.univ.sum (fun e : Fin 18 => if e ∉ M ∧ t (pair (L e)) ≠ t (pair (R e)) then 1 else 0)
    G.Connected ∧ G.IsRegularOfDegree 3 ∧ (∀ e, ¬ G.IsBridge e) ∧
    (∀ v, ∃! e : Fin 18, e ∈ M ∧ v ∈ ends e) ∧
    score q = 8 ∧ (∃ t : Fin 6 → Bool, score t = 12) ∧
    (∀ e ∈ M, q (pair (L e)) = q (pair (R e))) ∧
    (∀ e ∈ M,
      (Finset.univ.filter (fun f : Fin 18 => f ∉ M ∧ L e ∈ ends f ∧ q (pair (L f)) = q (pair (R f)))).card +
      (Finset.univ.filter (fun f : Fin 18 => f ∉ M ∧ R e ∈ ends f ∧ q (pair (L f)) = q (pair (R f)))).card ≤ 2) := by
  intro L R ends G M pair q score
  refine ⟨in1334_conn, in1334_reg, in1334_nobridge, ?_, ?_, ?_, ?_, ?_⟩
  · have hcard : ∀ v : Fin 12, (Finset.univ.filter fun e : Fin 18 =>
        e ∈ ({2,4,6,8,11,14} : Finset (Fin 18)) ∧ v ∈ in1334_ends e).card = 1 := by
      decide +kernel
    intro v
    obtain ⟨a, ha⟩ := Finset.card_eq_one.1 (hcard v)
    have hmem : ∀ y, y ∈ (Finset.univ.filter fun e : Fin 18 =>
        e ∈ ({2,4,6,8,11,14} : Finset (Fin 18)) ∧ v ∈ in1334_ends e) ↔ y = a := by
      intro y; rw [ha, Finset.mem_singleton]
    refine ⟨a, ?_, fun y hy => (hmem y).1 ?_⟩
    · have := (hmem a).2 rfl
      rw [Finset.mem_filter] at this
      exact this.2
    · rw [Finset.mem_filter]; exact ⟨Finset.mem_univ _, hy⟩
  · decide +kernel
  · exact ⟨![false,true,true,false,false,true], by decide +kernel⟩
  · decide +kernel
  · decide +kernel
