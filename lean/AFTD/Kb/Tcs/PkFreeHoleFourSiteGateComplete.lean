import AFTD.Prelude
import AFTD.Kb.Tcs.PkFreeHoleTailAttachmentOutsideShortArc
import AFTD.Kb.Tcs.IsPkFree
import AFTD.Kb.Tcs.G

/-!
# pk_free_hole_four_site_gate_complete

Topic: graphs   Node: 4ea0150e292f

Provenance: helper lemma. OP-606, longest-hole campaign in arXiv:2610.36290. Experiments 44743, 44746, 44748 and 44749.

Suppose a vertex outside an induced k-cycle in a P_k-free graph, k at least five, has at least one neighbor on the cycle and all such neighbors lie among its first four consecutive vertices. In any connected set D outside the closed neighborhood of that cycle, this vertex is adjacent to all of D as soon as it sees one vertex of D.
-/

namespace Op606Gate

private def path3 {V : Type*} (G : SimpleGraph V) (x y z : V) (hxy : G.Adj x y) (hyz : G.Adj y z)
    (hxz : ¬G.Adj x z) (hne : x ≠ z) : SimpleGraph.pathGraph 3 ↪g G where
  toFun := ![x,y,z]
  inj' := by
    have h₁ := hxy.ne
    have h₂ := hyz.ne
    intro i j h
    fin_cases i <;> fin_cases j <;> simp_all
  map_rel_iff' := by
    have h₁ := hxy.symm
    have h₂ := hyz.symm
    have h₃ : ¬G.Adj z x := fun h => hxz h.symm
    intro i j
    change G.Adj (![x,y,z] i) (![x,y,z] j) ↔ (SimpleGraph.pathGraph 3).Adj i j
    fin_cases i <;> fin_cases j <;> simp_all [SimpleGraph.pathGraph_adj]

end Op606Gate

theorem pk_free_hole_four_site_gate_complete {V : Type*} (G : SimpleGraph V) {k : ℕ}
    (hk : 5 ≤ k) (hp : IsPkFree G k) (f : SimpleGraph.cycleGraph k ↪g G)
    (D : Set V) (hD : (G.induce D).Preconnected)
    (far : ∀ x∈D, ∀ j, x ≠ f j ∧ ¬G.Adj x (f j))
    (a : V) (ha : ∀ j, a ≠ f j) (touch : ∃ j, G.Adj a (f j))
    (arc : ∀ j, G.Adj a (f j) → j.val < 4) (meet : ∃ x∈D, G.Adj a x) :
    ∀ x ∈ D, G.Adj a x := by
  classical
  have hop (u v : D) (uv : (G.induce D).Adj u v) (hu : G.Adj a u.val) : G.Adj a v.val := by
    by_contra hv
    have hva : ¬G.Adj v.val a := fun h => hv h.symm
    have hne : v.val ≠ a := by
      intro he
      obtain ⟨i,hi⟩ := touch
      exact (far v.val v.property i).2 (he ▸ hi)
    let p := Op606Gate.path3 G v.val u.val a uv.symm hu.symm hva hne
    have apart (i : Fin 3) (j : Fin k) : p i ≠ f j := by
      fin_cases i
      · exact (far v.val v.property j).1
      · exact (far u.val u.property j).1
      · exact ha j
    have onlyEnd (i : Fin 3) (j : Fin k) (h : G.Adj (p i) (f j)) : i=2 := by
      fin_cases i
      · exact ((far v.val v.property j).2 h).elim
      · exact ((far u.val u.property j).2 h).elim
      · rfl
    obtain ⟨j,hj,h⟩ := pk_free_hole_tail_attachment_outside_short_arc G (by decide : 0 < 3) (by omega)
      hp f p apart 2 (by decide) onlyEnd touch
    exact (not_lt_of_ge hj) (arc j h)
  have pass {u v : D} (w : (G.induce D).Walk u v) : G.Adj a u.val → G.Adj a v.val := by
    induction w with
    | nil => exact id
    | cons e _ ih => exact fun h => ih (hop _ _ e h)
  obtain ⟨u,hu,adj⟩ := meet
  intro v hv
  exact pass ((hD ⟨u,hu⟩ ⟨v,hv⟩).some) adj
