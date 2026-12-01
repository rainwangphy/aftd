import AFTD.Prelude
import AFTD.Kb.Tcs.PkFreeLosingMiddleHoleDoublePrivateDegree
import AFTD.Kb.Tcs.PkFreeCopBoundOfHighDegreeComplementAcyclic
import AFTD.Kb.Tcs.PkFreeCopWinOfMiddleHoleStatesThroughEdge
import AFTD.Kb.Tcs.CopsCanWinFrom
import AFTD.Kb.Tcs.HasCopWinStrategy
import AFTD.Kb.Tcs.PkFreeMinimalCopCounterexampleLosingHoleThroughEveryEdge
import AFTD.Kb.Tcs.IsPkFree

/-!
# pk_free_cop_bound_of_double_private_degree_complement_acyclic

Topic: graphs   Node: 6f57d9bdde4c

Provenance: helper lemma. OP-606, arXiv:2610.36290, Conjecture 1.1.

For k at least six, k minus three cops win on every finite connected graph with no induced k-vertex path if the complement on the vertices of degree at least 2k minus 6 is a forest. In particular maximum degree at most 2k minus 7 suffices.
-/

namespace Op606High

theorem edge_witness_twice {V : Type*} [Fintype V] (G : SimpleGraph V) [DecidableRel G.Adj]
    (hc : G.Connected) {k : ℕ} (hk : 6≤k) (hp : IsPkFree G k) (lose : ¬HasCopWinStrategy G (k-3))
    (minimal : ∀ T : Set V, T≠Set.univ → (G.induce T).Connected → HasCopWinStrategy (G.induce T) (k-3))
    (v b : V) (vb : G.Adj v b) :
    ∃ r u, 2*k-6 ≤ G.degree r ∧ v≠r ∧ ¬G.Adj v r ∧ ¬G.Adj b r ∧ G.Adj v u ∧ G.Adj u r := by
  obtain ⟨f,s,hs,⟨i,hi,ei⟩,⟨j,hj,ej⟩,C,al,lost⟩ :=
    pk_free_minimal_cop_counterexample_losing_hole_through_every_edge G hc (by omega) hp lose minimal v b vb
  let zero : Fin k := ⟨0,by omega⟩
  have dif : i≠s := fun eq => by have t:=congrArg Fin.val eq; omega
  have iz : i≠zero := fun eq => by have t:=congrArg Fin.val eq; change i.val=0 at t; omega
  refine ⟨f s,f zero,pk_free_losing_middle_hole_double_private_degree G hk hp f s hs C al lost,?_,?_,?_,?_,?_⟩
  · rw [←ei]; exact fun eq => dif (f.injective eq)
  · rw [←ei]; intro e
    have h := (Op606Canonical.cycle_nat i s).mp (f.map_rel_iff.mp e)
    omega
  · rw [←ej]; intro e
    have h := (Op606Canonical.cycle_nat j s).mp (f.map_rel_iff.mp e)
    omega
  · rw [←ei]
    exact f.map_rel_iff.mpr ((Op606Canonical.cycle_nat i zero).mpr (.inr (.inr (.inr ⟨rfl,hi,iz⟩))))
  · exact f.map_rel_iff.mpr ((Op606Canonical.cycle_nat zero s).mpr (.inl (by simpa [zero] using hs.symm)))

end Op606High

theorem pk_free_cop_bound_of_double_private_degree_complement_acyclic {V : Type*} [Fintype V] (G : SimpleGraph V)
    [DecidableRel G.Adj] (hc : G.Connected) {k : ℕ} (hk : 6≤k) (hp : IsPkFree G k)
    (forest : (Gᶜ.induce {v | 2*k-6 ≤ G.degree v}).IsAcyclic) : HasCopWinStrategy G (k-3) := by
  classical
  let claim (n : ℕ) := ∀ (W : Type _) [Fintype W] (H : SimpleGraph W) [DecidableRel H.Adj], Fintype.card W=n →
    H.Connected → IsPkFree H k → (Hᶜ.induce {v | 2*k-6 ≤ H.degree v}).IsAcyclic → HasCopWinStrategy H (k-3)
  have all (n : ℕ) : claim n := by
    induction n using Nat.strong_induction_on with
    | h n ih =>
      intro W _ H _ size conn noPath ac
      by_contra lose
      have min (T : Set W) (proper : T≠Set.univ) (ct : (H.induce T).Connected) :
          HasCopWinStrategy (H.induce T) (k-3) := by
        have ne : ∃ x, x∉T := by by_contra! full; exact proper (Set.eq_univ_of_forall full)
        obtain ⟨x,hx⟩ := ne
        apply ih (Fintype.card T) (size ▸ Fintype.card_subtype_lt hx) T (H.induce T) rfl ct _ (Op606High.hereditary H (2*k-6) ac T)
        rintro ⟨f⟩
        exact noPath ⟨f.trans (SimpleGraph.Embedding.induce T)⟩
      have neighbor (x : W) : ∃ b, H.Adj x b := by
        by_contra! isolated
        apply lose
        refine ⟨fun _ => x,fun r => .capture _ _ ⟨⟨0,by omega⟩,?_⟩⟩
        have back {y z} (p : H.Walk y z) (eq : y=x) : y=z := by
          cases p with
          | nil => rfl
          | cons e _ => exact (isolated _ (eq ▸ e)).elim
        exact back (conn x r).some rfl
      let U := {x : W | 2*k-6 ≤ H.degree x}
      let F := Hᶜ.induce U
      have witness := Op606High.edge_witness_twice H conn hk noPath lose min
      obtain ⟨b,ab⟩ := neighbor conn.nonempty.some
      obtain ⟨r,_,hr,_,_,_,_,_⟩ := witness _ b ab
      apply Op606High.two_neighbors_force_cycle F ⟨r,hr⟩ _ ac
      intro v
      obtain ⟨b,vb⟩ := neighbor v.val
      obtain ⟨r,u,high,vr,novr,_,vu,ur⟩ := witness _ b vb
      obtain ⟨s,_,large,vs,novs,nous,_,_⟩ := witness _ u vu
      refine ⟨⟨r,high⟩,⟨s,large⟩,?_,(H.compl_adj _ _).mpr ⟨vr,novr⟩,(H.compl_adj _ _).mpr ⟨vs,novs⟩⟩
      intro eq
      have rs : r=s := congrArg Subtype.val eq
      exact nous (rs ▸ ur)
  exact all (Fintype.card V) V G rfl hc hp forest
