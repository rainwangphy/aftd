import AFTD.Prelude
import AFTD.Kb.Tcs.SteinerForestInstance
import AFTD.Kb.Tcs.SteinerLpVal
import AFTD.Kb.Tcs.SteinerOptVal
import AFTD.Kb.Tcs.SteinerForestInstanceFintype
import AFTD.Kb.Tcs.SteinerForestInstanceDecidableEq
import AFTD.Kb.Tcs.SteinerSeparates
import AFTD.Kb.Tcs.SteinerCutEdges
import AFTD.Kb.Tcs.SteinerLpFeasible
import AFTD.Kb.Tcs.SteinerOptFeasible

/-!
# steiner_forest_instance_lp_val_le_opt_val

Topic: approximation   Node: 0613d3f794b3

Provenance: formalization of a published result. Source: folklore

For every SteinerForestInstance I and every demand k : ℕ, the fractional cut LP value steiner_lp_val I.G I.c I.P k is at most the integer optimum value steiner_opt_val I.G I.c I.P k.
-/

open Classical in
lemma steiner_forest_instance_lp_val_le_opt_val_cut_edges_nonempty_of_walk
    {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) (S : Finset V) {u v : V} (p : G.Walk u v) (hu : u ∈ S) (hv : v ∉ S) :
    (steiner_cut_edges G S).Nonempty := by
  induction p with
  | nil =>
    exact False.elim (hv hu)
  | @cons u' w v' h p ih =>
    by_cases hw : w ∈ S
    · exact ih hw hv
    · refine ⟨s(u', w), ?_⟩
      rw [steiner_cut_edges, Finset.mem_filter]
      refine ⟨SimpleGraph.mem_edgeFinset.mpr h, u', w, rfl, Or.inl ⟨hu, hw⟩⟩

open Classical in
lemma steiner_forest_instance_lp_val_le_opt_val_opt_feasible_const_k
    (I : SteinerForestInstance) (k : ℕ) :
    steiner_opt_feasible I.G I.P k (fun _ => k) := by
  intro S hS
  rcases hS with ⟨u, v, hP, (⟨hu, hv⟩ | ⟨hu, hv⟩)⟩
  · have hr : I.G.Reachable u v := I.P_reachable u v hP
    rcases hr with ⟨p⟩
    have hne : (steiner_cut_edges I.G S).Nonempty :=
      steiner_forest_instance_lp_val_le_opt_val_cut_edges_nonempty_of_walk I.G S p hu hv
    have hcard : 1 ≤ (steiner_cut_edges I.G S).card :=
      Finset.card_pos.mpr hne
    simp only [Finset.sum_const, nsmul_eq_mul]
    calc k = 1 * k := (one_mul k).symm
      _ ≤ (steiner_cut_edges I.G S).card * k := Nat.mul_le_mul_right k hcard
  · have hP' : s(v, u) ∈ I.P := by rwa [Sym2.eq_swap]
    have hr : I.G.Reachable v u := I.P_reachable v u hP'
    rcases hr with ⟨p⟩
    have hne : (steiner_cut_edges I.G S).Nonempty :=
      steiner_forest_instance_lp_val_le_opt_val_cut_edges_nonempty_of_walk I.G S p hv hu
    have hcard : 1 ≤ (steiner_cut_edges I.G S).card :=
      Finset.card_pos.mpr hne
    simp only [Finset.sum_const, nsmul_eq_mul]
    calc k = 1 * k := (one_mul k).symm
      _ ≤ (steiner_cut_edges I.G S).card * k := Nat.mul_le_mul_right k hcard

open Classical in
lemma steiner_forest_instance_lp_val_le_opt_val_lp_feasible_of_opt_feasible
    (I : SteinerForestInstance) (k : ℕ)
    (z : Sym2 I.V → ℕ) (hz : steiner_opt_feasible I.G I.P k z) :
    steiner_lp_feasible I.G I.P k (fun e => (z e : ℝ)) := by
  refine ⟨fun e => Nat.cast_nonneg _, ?_⟩
  intro S hS
  have hzS := hz S hS
  have hcast : (k : ℝ) ≤ ((∑ e ∈ steiner_cut_edges I.G S, z e : ℕ) : ℝ) := Nat.cast_le.mpr hzS
  rwa [Nat.cast_sum] at hcast

open Classical in
/-- For any instance I and demand k, the fractional LP value is at most the integer optimum value. -/
theorem steiner_forest_instance_lp_val_le_opt_val (I : SteinerForestInstance) (k : ℕ) :
    steiner_lp_val I.G I.c I.P k ≤ steiner_opt_val I.G I.c I.P k := by
  unfold steiner_lp_val steiner_opt_val
  have hsub : { v | ∃ z : Sym2 I.V → ℕ, steiner_opt_feasible I.G I.P k z ∧
      v = ∑ e ∈ I.G.edgeFinset, I.c e * (z e : ℝ) } ⊆
    { v | ∃ x : Sym2 I.V → ℝ, steiner_lp_feasible I.G I.P k x ∧
      v = ∑ e ∈ I.G.edgeFinset, I.c e * x e } := by
    rintro v ⟨z, hz, rfl⟩
    exact ⟨fun e => (z e : ℝ),
      steiner_forest_instance_lp_val_le_opt_val_lp_feasible_of_opt_feasible I k z hz, rfl⟩
  have hnonempty : ({ v | ∃ z : Sym2 I.V → ℕ, steiner_opt_feasible I.G I.P k z ∧
      v = ∑ e ∈ I.G.edgeFinset, I.c e * (z e : ℝ) } : Set ℝ).Nonempty := by
    exact ⟨∑ e ∈ I.G.edgeFinset, I.c e * (k : ℝ), fun _ => k,
      steiner_forest_instance_lp_val_le_opt_val_opt_feasible_const_k I k, rfl⟩
  have hbdd : BddBelow { v | ∃ x : Sym2 I.V → ℝ, steiner_lp_feasible I.G I.P k x ∧
      v = ∑ e ∈ I.G.edgeFinset, I.c e * x e } := by
    refine ⟨0, ?_⟩
    rintro v ⟨x, hx, rfl⟩
    apply Finset.sum_nonneg
    intro e _
    exact mul_nonneg (I.c_nonneg e) (hx.1 e)
  exact csInf_le_csInf hbdd hnonempty hsub
