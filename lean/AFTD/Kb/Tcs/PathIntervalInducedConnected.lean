import AFTD.Prelude

/-!
# path_interval_induced_connected

Topic: graphs   Node: a2741827b3f5

Provenance: helper lemma. Path block count toward arXiv:2612.00029, Conjecture 1.

A nonempty interval of a finite path induces a connected graph.
-/

theorem path_interval_induced_connected (n : ℕ) (a b : Fin n) (hab : a≤b) :
    ((SimpleGraph.pathGraph n).induce {v : Fin n | a≤v ∧ v≤b}).Connected := by
  let T := {v : Fin n | a≤v ∧ v≤b}
  have hab' : a.val ≤ b.val := hab
  let e : Fin (b.val-a.val+1) ≃ T :=
    { toFun := fun v => ⟨⟨a.val+v.val,by have := v.isLt; have := b.isLt; omega⟩,
        by
          have hv := v.isLt
          constructor
          · change a.val ≤ a.val+v.val
            omega
          · change a.val+v.val ≤ b.val
            omega⟩
      invFun := fun v => ⟨v.val.val-a.val,by
        have hv1 : a.val ≤ v.val.val := v.property.1
        have hv2 : v.val.val ≤ b.val := v.property.2
        omega⟩
      left_inv := by intro v; apply Fin.ext; simp
      right_inv := by
        intro v
        apply Subtype.ext
        apply Fin.ext
        change a.val+(v.val.val-a.val)=v.val.val
        have hv1 : a.val ≤ v.val.val := v.property.1
        omega }
  let f : (SimpleGraph.pathGraph (b.val-a.val+1)) ≃g
      ((SimpleGraph.pathGraph n).induce T) :=
    { toEquiv := e
      map_rel_iff' := by
        intro u v
        change (SimpleGraph.pathGraph n).Adj (e u).val (e v).val ↔
          (SimpleGraph.pathGraph (b.val-a.val+1)).Adj u v
        rw [SimpleGraph.pathGraph_adj,SimpleGraph.pathGraph_adj]
        change a.val+u.val+1=a.val+v.val ∨ a.val+v.val+1=a.val+u.val ↔
          u.val+1=v.val ∨ v.val+1=u.val
        omega }
  exact f.connected_iff.mp (SimpleGraph.pathGraph_connected (b.val-a.val))
