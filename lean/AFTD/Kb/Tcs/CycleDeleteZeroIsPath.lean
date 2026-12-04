import AFTD.Prelude
import AFTD.Kb.Tcs.CycleGraphAdjIffSuccMod

/-!
# cycle_delete_zero_is_path

Topic: graphs   Node: 7e00b716fffb

Provenance: helper lemma. Cycle block signature toward arXiv:2612.00029, Conjecture 1.

Deleting the zero vertex from a cycle of order at least two gives a path on the remaining vertices.
-/

theorem cycle_delete_zero_is_path (n : ℕ) (hn : 2≤n) :
    Nonempty ((SimpleGraph.pathGraph (n-1)) ≃g
      ((SimpleGraph.cycleGraph n).induce {v : Fin n | v ≠ ⟨0,by omega⟩})) := by
  let T : Set (Fin n) := {v | v ≠ ⟨0,by omega⟩}
  let e : Fin (n-1) ≃ T :=
    { toFun := fun v => ⟨⟨v.val+1,by have := v.isLt; omega⟩,
        by intro h; have hh := congrArg Fin.val h; simp only [Fin.val_mk] at hh; omega⟩
      invFun := fun v => ⟨v.val.val-1,by
        have hv' : v.val.val ≠ 0 := by
          intro h
          apply v.property
          exact Fin.ext h
        have hv := v.val.isLt
        omega⟩
      left_inv := by intro v; apply Fin.ext; simp
      right_inv := by
        intro v
        apply Subtype.ext
        apply Fin.ext
        change v.val.val-1+1=v.val.val
        have hv : v.val.val ≠ 0 := by intro h; apply v.property; exact Fin.ext h
        omega }
  let f : SimpleGraph.pathGraph (n-1) ≃g (SimpleGraph.cycleGraph n).induce T :=
    { toEquiv := e
      map_rel_iff' := by
        intro u v
        change (SimpleGraph.cycleGraph n).Adj (e u).val (e v).val ↔
          (SimpleGraph.pathGraph (n-1)).Adj u v
        rw [cycle_graph_adj_iff_succ_mod n hn,SimpleGraph.pathGraph_adj]
        change (u.val+1+1)%n=v.val+1 ∨ (v.val+1+1)%n=u.val+1 ↔
          u.val+1=v.val ∨ v.val+1=u.val
        have hu := u.isLt
        have hv := v.isLt
        have hnu : u.val+1+1 ≤ n := by omega
        have hnv : v.val+1+1 ≤ n := by omega
        have hmu : (u.val+1+1)%n = if u.val+1+1=n then 0 else u.val+1+1 := by
          split
          · rename_i h; rw [h,Nat.mod_self]
          · rw [Nat.mod_eq_of_lt (by omega)]
        have hmv : (v.val+1+1)%n = if v.val+1+1=n then 0 else v.val+1+1 := by
          split
          · rename_i h; rw [h,Nat.mod_self]
          · rw [Nat.mod_eq_of_lt (by omega)]
        rw [hmu,hmv]
        split <;> split <;> omega }
  exact ⟨f⟩
