import AFTD.Prelude
import AFTD.Kb.GameTheoryEconomics.TotalPreorder
import AFTD.Kb.GameTheoryEconomics.LinearOrderToTotalPreorder

/-!
# recaman_abstract_interval_band_higher_direct_obstruction

Topic: combinatorics   Node: f9ee943a4deb

Provenance: helper lemma. OP-2872, https://arxiv.org/html/2612.03291v1 §7; a finite abstract obstruction to a graph-only strengthening.

There is an explicit four-request ordered interval-and-height-band graph with a full injective prior matching and a backward-closed blocked set that admits no direct repair through a later higher owner. The graph is not asserted to arise from a sign walk.
-/

theorem recaman_abstract_interval_band_higher_direct_obstruction :
    let starts : Fin 4 → ℕ := ![0,2,5,0]
    let times : Fin 4 → ℕ := ![4,7,10,12]
    let heights : Fin 4 → ℤ := ![0,1,2,-2]
    let resourceTimes : Fin 4 → ℕ := ![0,2,5,8]
    let resourceHeights : Fin 4 → ℤ := ![-1,1,2,3]
    let eligible := fun i j => starts i ≤ resourceTimes j ∧ resourceTimes j < times i ∧
      |resourceHeights j - heights i| ≤ (1 : ℤ)
    let prev : Finset (Fin 4) := {0,1,2}
    let reached : Finset (Fin 4) := {0,3}
    ∃ f : Fin 4 → Fin 4,
      (∀ i ∈ prev, eligible i (f i)) ∧ (∀ i ∈ prev, ∀ k ∈ prev, f i = f k → i = k) ∧
      (∀ i ∈ reached, ∀ v ∈ prev, v < i → eligible i (f v) → v ∈ reached) ∧
      (∀ i ∈ reached, ∀ j, eligible i j → ∃ v ∈ prev, f v = j) ∧
      ¬ ∃ a ∈ reached, a ∈ prev ∧ ∃ b ∈ prev, a < b ∧ heights a < heights b ∧
        eligible a (f b) ∧ ∃ j, eligible b j ∧ ∀ v ∈ prev, f v ≠ j := by
  set_option maxRecDepth 8192 in
    set_option maxHeartbeats 3000000 in
      dsimp only
      refine ⟨![0,1,2,0],?_⟩
      norm_num [Fin.forall_fin_succ, Fin.exists_fin_succ, Matrix.cons_val_zero,
        Matrix.cons_val_one, Matrix.cons_val_two, Matrix.cons_val_three]
