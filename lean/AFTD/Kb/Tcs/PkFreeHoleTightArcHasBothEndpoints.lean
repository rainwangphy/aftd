import AFTD.Prelude
import AFTD.Kb.Tcs.PkFreeHoleTailAttachmentOutsideShortArc
import AFTD.Kb.Tcs.IsPkFree

/-!
# pk_free_hole_tight_arc_has_both_endpoints

Topic: graphs   Node: e31c55e00f04

Provenance: helper lemma. OP-606, longest-hole campaign in arXiv:2610.36290. Experiments 44743, 44746, 44748 and 44749.

Suppose an induced d-vertex path is disjoint from an induced k-cycle in a graph without an induced k-vertex path, with d positive and d+1 less than k. Only the last path vertex touches the cycle. If its cycle neighbors all lie in the first d+2 consecutive sites, it is adjacent to both endpoints of this arc.
-/

theorem pk_free_hole_tight_arc_has_both_endpoints {V : Type*} (G : SimpleGraph V) {k d : ℕ}
    (hd : 0<d) (hk : d+1<k) (hp : IsPkFree G k) (f : SimpleGraph.cycleGraph k ↪g G)
    (p : SimpleGraph.pathGraph d ↪g G) (apart : ∀ i j, p i ≠ f j)
    (e : Fin d) (he : e.val+1=d) (onlyEnd : ∀ i j, G.Adj (p i) (f j) → i=e)
    (touch : ∃ j, G.Adj (p e) (f j)) (arc : ∀ j, G.Adj (p e) (f j) → j.val ≤ d+1) :
    G.Adj (p e) (f ⟨0,by omega⟩) ∧ G.Adj (p e) (f ⟨d+1,hk⟩) := by
  letI : NeZero k := ⟨by omega⟩
  let shift : SimpleGraph.cycleGraph k ↪g G := {
    toFun := fun j => f (j+1)
    inj' := fun _ _ h => add_right_cancel (f.injective h)
    map_rel_iff' := by
      intro i j
      change G.Adj (f (i+1)) (f (j+1)) ↔ (SimpleGraph.cycleGraph k).Adj i j
      rw [f.map_rel_iff]
      simp only [SimpleGraph.cycleGraph_adj',add_sub_add_right_eq_sub] }
  obtain ⟨a,ha,adjA⟩ := pk_free_hole_tail_attachment_outside_short_arc G hd hk hp f p apart e he onlyEnd touch
  have ha' : a=⟨d+1,hk⟩ := Fin.ext (le_antisymm (arc a adjA) ha)
  have touch' : ∃ j, G.Adj (p e) (shift j) := by
    obtain ⟨j,hj⟩ := touch
    refine ⟨j-1,?_⟩
    change G.Adj (p e) (f (j-1+1))
    simpa using hj
  obtain ⟨j,hj,hadj⟩ := pk_free_hole_tail_attachment_outside_short_arc G hd hk hp shift p
      (fun i j => apart i (j+1)) e he (fun i j => onlyEnd i (j+1)) touch'
  change G.Adj (p e) (f (j+1)) at hadj
  have bound := arc _ hadj
  have hwrap : (j+1 : Fin k).val=0 := by
    have hjk := j.isLt
    have hv : (j+1 : Fin k).val=(j.val+1)%k := by
      rw [Fin.val_add,Fin.val_one']
      simp [Nat.mod_eq_of_lt (show 1<k by omega)]
    rw [hv] at bound ⊢
    by_cases h : j.val+1<k
    · rw [Nat.mod_eq_of_lt h] at bound
      omega
    · rw [show j.val+1=k by omega,Nat.mod_self]
  exact ⟨(Fin.ext hwrap : j+1=⟨0,by omega⟩) ▸ hadj,ha' ▸ adjA⟩
