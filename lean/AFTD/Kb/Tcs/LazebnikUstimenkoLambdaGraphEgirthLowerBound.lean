import AFTD.Prelude
import AFTD.Kb.Tcs.LazebnikUstimenkoLambdaGraph
import AFTD.Kb.Tcs.LuCycleLengthBound

/-!
# lazebnik_ustimenko_lambda_graph_egirth_lower_bound

Topic: graphs   Node: 2a5954784bb2

Provenance: formalization of a published result. Source: arXiv:2612.15984 (Proof of the girth conjecture for D(k,q) in characteristic 2), inequality (4) (g(Lambda_{k,q}) ≥ g_k for k ≥ 2), quoted there from earlier work; the Lean states it for an arbitrary field, not only a finite one (extra generality: the known argument by the closed form of backtrackless walks does not use finiteness, but this is not claimed by the paper).

Girth lower bound for D(k,q). Let F be a field (F : Type with `Field F`; no finiteness is assumed) and k ≥ 2 a natural number. Then the extended girth (`SimpleGraph.egirth`, a value in ℕ∞, equal to ⊤ if there is no cycle) of `lazebnik_ustimenko_lambda_graph F k` is at least g_k, where g_k is the natural number k + 4 if k is even and k + 5 if k is odd (cast to ℕ∞).
-/

theorem lazebnik_ustimenko_lambda_graph_egirth_lower_bound (F : Type) [Field F] (k : ℕ) (hk : 2 ≤ k) : (((if Even k then k + 4 else k + 5 : ℕ) : ℕ∞)) ≤ (lazebnik_ustimenko_lambda_graph F k).egirth := by
  rw [SimpleGraph.le_egirth]
  intro v p hp
  have hlo := lu_cycle_length_bound hk p hp
  let col : (lazebnik_ustimenko_lambda_graph F k).Coloring Bool := SimpleGraph.Coloring.mk
    (fun v => v.isLeft) (by intro v w h; rw [LUWalk.flip h]; cases w <;> simp)
  have he : Even p.length := (col.even_length_iff_congr p).mpr Iff.rfl
  have hh : (if Even k then k + 4 else k + 5) ≤ p.length := by
    rw [Nat.even_iff] at he
    simp only [Nat.even_iff]
    split <;> omega
  exact_mod_cast hh
