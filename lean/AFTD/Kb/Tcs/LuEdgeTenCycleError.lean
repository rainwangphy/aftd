import AFTD.Prelude
import AFTD.Kb.Tcs.LazebnikUstimenkoLambdaGraph
import AFTD.Kb.Tcs.LuCycleLengthBound
import AFTD.Kb.Tcs.SimpleGraphCyclesStartingWithEdge
import AFTD.Kb.Tcs.LuEdgeTenCycleCount
import AFTD.Kb.GameTheoryEconomics.TotalPreorder
import AFTD.Kb.GameTheoryEconomics.LinearOrderToTotalPreorder

/-!
# lu_edge_ten_cycle_error

Topic: graphs   Node: e58f96e1c87a

Provenance: helper lemma. OP-3535. Transfer method as in lu_cycle_half_trace and lu_trace_girth for OP-3475, applied to counting at a specified edge.

For finite fields of size q at least five and dimension five or six, the distance from the count of simple 10-cycles with prescribed initial edge to q⁴ is at most 7q³.
-/

set_option maxHeartbeats 1600000

theorem lu_edge_ten_cycle_error {F : Type} [Field F] [Finite F]
    {k : ℕ} (hk : k=5 ∨ k=6) (hq : 5 ≤ Nat.card F)
    {x y : LUWalk.V F k} (a : (lazebnik_ustimenko_lambda_graph F k).Adj x y) :
    Nat.dist (simple_graph_cycles_starting_with_edge (lazebnik_ustimenko_lambda_graph F k)
      x y 10) (Nat.card F ^ 4) ≤ 7 * Nat.card F ^ 3 := by
  classical
  let T := {b : F // b^2 + 3*b + 1 = 0}
  have ht : Nat.card T ≤ 2 := by
    haveI := Fintype.ofFinite T
    by_cases h : Nonempty T
    · let b := Classical.choice h
      have ab (c : T) : c.val = b.val ∨ c.val = -3 - b.val := by
        have q : (c.val-b.val)*(c.val-(-3-b.val)) = 0 := by
          linear_combination c.property - b.property
        simpa [sub_eq_zero] using mul_eq_zero.mp q
      let f (c : T) := decide (c.val = b.val)
      have inj : Function.Injective f := by
        intro c d eq
        apply Subtype.ext
        have iff : c.val=b.val ↔ d.val=b.val := by simpa [f] using eq
        exact (ab c).elim (fun h => h.trans (iff.mp h).symm) fun h =>
          (ab d).elim (fun g => (iff.mpr g).trans g.symm) fun g => h.trans g.symm
      exact (Nat.card_le_card_of_injective _ inj).trans (by simp)
    · letI := not_nonempty_iff.mp h
      simp
  rw [lu_edge_ten_cycle_count hk a]
  generalize hv : Nat.card T = r at ht
  obtain ⟨m,hm⟩ := Nat.exists_eq_add_of_le hq
  rw [hm,Nat.dist]
  have low : (5+m-1)^2*((5+m-2)*(5+m-3)+(5+m)*r) ≤ (5+m)^4 := by
    calc
      _ ≤ (5+m-1)^2*((5+m-2)*(5+m-3)+(5+m)*2) := by gcongr
      _ ≤ _ := by
        rw [Nat.add_comm 5 m]
        simp; nlinarith [Nat.zero_le (m^2),Nat.zero_le (m^3)]
  have upper : (5+m)^4 ≤ (5+m-1)^2*((5+m-2)*(5+m-3)+(5+m)*r)+7*(5+m)^3 := by
    calc
      _ ≤ (5+m-1)^2*((5+m-2)*(5+m-3)+(5+m)*0)+7*(5+m)^3 := by
        rw [Nat.add_comm 5 m]
        simp; nlinarith [Nat.zero_le (m^2),Nat.zero_le (m^3)]
      _ ≤ _ := by gcongr;omega
  omega
