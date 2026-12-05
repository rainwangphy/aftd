import AFTD.Prelude
import AFTD.Kb.Tcs.SimpleWalkTwoPendantCoreSuperposition
import AFTD.Kb.Tcs.SimpleWalkLollipopCoreProfile
import AFTD.Kb.Tcs.SimpleWalkMeanHitCompleteGraph
import AFTD.Kb.Tcs.TreeAttachPendantPathGeometry
import AFTD.Kb.Tcs.SimpleWalkMeanHitDirichletRec
import AFTD.Kb.Tcs.SimpleWalkMeanHit
import AFTD.Kb.Tcs.TreeAttachPendantPath

/-!
# simple_walk_two_pendant_clique_core_profile

Topic: graphs   Node: 97150d0707eb

Provenance: helper lemma. Directed hitting-time analysis for OP-2435, arXiv:2611.34295.

In a clique carrying two pendant paths at arbitrary vertices, the hitting time between distinct core vertices x and y is twice the total edge count plus twice the difference of their attached path lengths, divided by the clique order.
-/

theorem simple_walk_two_pendant_clique_core_profile (a b p : ℕ) (r s x y : Fin p)
    (ha : 0 < a) (hb : 0 < b) :
    let G := (⊤ : SimpleGraph (Fin p))
    let S := tree_attach_pendant_path a (tree_attach_pendant_path b G s) (.inr r)
    let m : ℚ := (G.edgeFinset.card+(a+b) : ℕ)
    let load (v : Fin p) : ℚ := (if v=r then (a : ℚ) else 0) + (if v=s then (b : ℚ) else 0)
    simple_walk_mean_hit S (.inr (.inr x)) (.inr (.inr y)) =
      if x=y then 0 else 2*(m + load x-load y)/(p : ℚ) := by
  classical
  let G : SimpleGraph (Fin p) := ⊤
  letI : Nonempty (Fin p) := ⟨r⟩
  have hG : G.Connected := SimpleGraph.connected_top
  have h := simple_walk_two_pendant_core_superposition a b G r s x y ha hb hG
  let H := simple_walk_mean_hit (tree_attach_pendant_path a (tree_attach_pendant_path b G s) (.inr r))
  have hA := simple_walk_lollipop_core_profile p a r x y ha
  have hB := simple_walk_lollipop_core_profile p b s x y hb
  change H (.inr (.inr x)) (.inr (.inr y)) + simple_walk_mean_hit G x y =
    simple_walk_mean_hit (tree_attach_pendant_path a G r) (.inr x) (.inr y) +
    simple_walk_mean_hit (tree_attach_pendant_path b G s) (.inr x) (.inr y) at h
  dsimp only at hA hB ⊢
  by_cases hxy : x=y
  · subst x
    have hS := (tree_attach_pendant_path_geometry a (tree_attach_pendant_path b G s)
      (tree_attach_pendant_path_geometry b G hG s).1 (.inr r)).1
    rw [if_pos rfl]
    exact (simple_walk_mean_hit_dirichlet_rec _ _ hS).1
  · rw [if_neg hxy] at hA hB ⊢
    rw [hA,hB,simple_walk_mean_hit_complete_graph p y x hxy] at h
    rw [SimpleGraph.card_edgeFinset_top_eq_card_choose_two,Fintype.card_fin]
    push_cast
    rw [Nat.cast_choose_two]
    have hp : (p : ℚ) ≠ 0 := by exact_mod_cast (Nat.zero_lt_of_lt r.isLt).ne'
    change H (.inr (.inr x)) (.inr (.inr y)) = _
    apply (eq_div_iff hp).2
    have hh := congrArg (fun w : ℚ => w*(p : ℚ)) h
    try dsimp only at hh
    split_ifs at hh ⊢ <;> field_simp [hp] at hh <;> nlinarith only [hh]
