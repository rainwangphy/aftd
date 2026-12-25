import AFTD.Prelude
import AFTD.Kb.Tcs.MrGridCode

/-!
# not_mr_grid_code_zero

Topic: information   Node: 779087c9e1ba

Provenance: helper lemma. scout/2612-39280-an-unbounded-characteristic-gap-for-maximally-recoverable-g.md:271

For any additive commutative group $F$ and any grid dimensions $m \ge 2$ and $n \ge 2$, the all-zero matrix does not satisfy the maximally recoverable grid code condition.
-/

/-- The all-zero matrix does not define an MR grid code when m ≥ 2 and n ≥ 2. -/
theorem not_mr_grid_code_zero {F : Type*} [AddCommGroup F] {m n : ℕ} (hm : 2 ≤ m) (hn : 2 ≤ n) : ¬ mr_grid_code m n (fun _ _ => (0 : F)) := by
  intro h
  let r : Fin 2 → Fin m := fun i => ⟨i.val, lt_of_lt_of_le i.isLt hm⟩
  let c : Fin 2 → Fin n := fun i => ⟨i.val, lt_of_lt_of_le i.isLt hn⟩
  have hr : Function.Injective r := by
    intro a b hab
    exact Fin.ext (congrArg (fun x : Fin m => x.val) hab)
  have hc : Function.Injective c := by
    intro a b hab
    exact Fin.ext (congrArg (fun x : Fin n => x.val) hab)
  have hne := h 2 (by norm_num) r hr c hc
  simp at hne
