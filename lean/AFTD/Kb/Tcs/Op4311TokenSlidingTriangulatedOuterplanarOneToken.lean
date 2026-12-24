import AFTD.Prelude
import AFTD.Kb.Tcs.SimpleGraphIsTriangulatedOuterplanar
import AFTD.Kb.Tcs.TokenSlideReachable
import AFTD.Kb.Tcs.TokenSlidePath
import AFTD.Kb.Tcs.TokenSlideStep
import AFTD.Kb.GameTheoryEconomics.ArenaReachableTrans

/-!
# op_4311_token_sliding_triangulated_outerplanar_one_token

Topic: graphs   Node: 5c4555b9084e

Provenance: formalization of a published result. Source: arXiv:2612.35252 Sec. 6, Open Problem 2

For instances with a single token on a finite triangulated outerplanar graph G, token sliding reachability between singleton independent sets {u} and {v} is witnessed by a reconfiguration sequence of length at most |V|.
-/

lemma op_4311_token_sliding_triangulated_outerplanar_one_token_isIndepSet_singleton
  {V : Type} (G : SimpleGraph V) (u : V) :
  G.IsIndepSet (({u} : Finset V) : Set V) := by
  simp [SimpleGraph.isIndepSet_iff, Set.pairwise_singleton]

lemma op_4311_token_sliding_triangulated_outerplanar_one_token_step_singleton
  {V : Type} [DecidableEq V] (G : SimpleGraph V) {u v : V} (hadj : G.Adj u v) :
  token_slide_step G {u} {v} := by
  dsimp [token_slide_step]
  refine ⟨op_4311_token_sliding_triangulated_outerplanar_one_token_isIndepSet_singleton G u,
          op_4311_token_sliding_triangulated_outerplanar_one_token_isIndepSet_singleton G v,
          u, v, by simp, by simp [hadj.ne'], hadj, ?_⟩
  ext x
  simp

lemma op_4311_token_sliding_triangulated_outerplanar_one_token_path_of_walk
  {V : Type} [DecidableEq V] (G : SimpleGraph V) :
  ∀ {u v : V} (p : G.Walk u v), TokenSlidePath G p.length {u} {v} := by
  intro u v p
  induction p using SimpleGraph.Walk.concatRec with
  | Hnil =>
    rw [SimpleGraph.Walk.length_nil]
    exact TokenSlidePath.refl _ (op_4311_token_sliding_triangulated_outerplanar_one_token_isIndepSet_singleton G _)
  | Hconcat p hadj ih =>
    rw [SimpleGraph.Walk.length_concat]
    exact TokenSlidePath.step ih (op_4311_token_sliding_triangulated_outerplanar_one_token_step_singleton G hadj)

lemma op_4311_token_sliding_triangulated_outerplanar_one_token_singleton_step
  {V : Type} [DecidableEq V] (G : SimpleGraph V) {w : V} {K : Finset V}
  (hstep : token_slide_step G {w} K) :
  ∃ b, K = {b} ∧ G.Adj w b := by
  rcases hstep with ⟨-, -, a, b, ha, hb, hadj, hK⟩
  rw [Finset.mem_singleton] at ha
  subst ha
  rw [Finset.erase_singleton] at hK
  exact ⟨b, hK, hadj⟩

lemma op_4311_token_sliding_triangulated_outerplanar_one_token_reachable
  {V : Type} [DecidableEq V] (G : SimpleGraph V) {u v : V}
  (hreach : token_slide_reachable G {u} {v}) :
  G.Reachable u v := by
  have H : ∀ {I J : Finset V}, Relation.ReflTransGen (token_slide_step G) I J →
      ∀ {u : V}, I = {u} → ∃ w, J = {w} ∧ G.Reachable u w := by
    intro I J h
    induction h with
    | refl =>
      intro u hu
      subst hu
      exact ⟨u, rfl, SimpleGraph.Reachable.rfl⟩
    | tail hstep step ih =>
      intro u hu
      obtain ⟨w, rfl, hreach_uw⟩ := ih hu
      obtain ⟨b, rfl, hadj⟩ := op_4311_token_sliding_triangulated_outerplanar_one_token_singleton_step G step
      exact ⟨b, rfl, hreach_uw.trans hadj.reachable⟩
  obtain ⟨w, hw, hreach_uw⟩ := H hreach rfl
  have : v = w := Finset.singleton_inj.mp hw
  subst this
  exact hreach_uw

/-- Open Problem OP-4311 partial result: single-token sliding on triangulated outerplanar graphs has linear certificate length. -/
theorem op_4311_token_sliding_triangulated_outerplanar_one_token
  {V : Type} [Fintype V] [DecidableEq V] (G : SimpleGraph V)
  (hG : simple_graph_is_triangulated_outerplanar G) (u v : V)
  (hreach : token_slide_reachable G {u} {v}) :
  ∃ n ≤ Fintype.card V, TokenSlidePath G n {u} {v} := by
  have _ := hG
  have hr : G.Reachable u v := op_4311_token_sliding_triangulated_outerplanar_one_token_reachable G hreach
  obtain ⟨p, hp⟩ := hr.exists_isPath
  have hlen : p.length ≤ Fintype.card V := hp.length_lt.le
  have hpath : TokenSlidePath G p.length {u} {v} :=
    op_4311_token_sliding_triangulated_outerplanar_one_token_path_of_walk G p
  exact ⟨p.length, hlen, hpath⟩
