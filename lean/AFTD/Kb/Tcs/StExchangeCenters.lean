import AFTD.Prelude
import AFTD.Kb.Tcs.StRelabelGain
import AFTD.Kb.Tcs.StPairedBorder
import AFTD.Kb.Tcs.StLockedPathUnique

/-!
# st_exchange_centers

Topic: graphs   Node: f7093db99a49

Provenance: original. Related work: IN-4005, OP-3769. Conjecture 4 of arXiv:2612.21926. See state/campaigns/revised_st_conjecture.md. Use the parity principle in https://www.sciencedirect.com/science/article/pii/S009589561930125X and the rotation argument of arXiv:2406.07942, Lemma 2.4. See also https://backend.orbit.dtu.dk/ws/portalfiles/portal/138545849/1_s2.0_S0095895617300965_main.pdf, Proposition 1, for the related comparison of cycles.

Let P be a simple path of length at least two from x to y with x distinct from y in a finite graph. Let B consist of internal positions, pairwise nonadjacent along P with disjoint path neighborhoods. Their path neighbors form the border. Let f be an involution taking B outside P and fixing all other path vertices, with f(b) adjacent in the graph to both path neighbors of b for each b in B. Let D be any symmetric relation mapped by f to graph edges. Every D edge within the path vertices has an endpoint in B and neither endpoint on the border. Every D-closed set avoiding x,y contains an even number of path vertices outside the border. Then there exists a strictly longer simple path between x,y.
-/

open SimpleGraph SimpleGraph.Walk STPin

theorem st_exchange_centers {V : Type*} [Finite V] {G : SimpleGraph V} {x y : V}
    (xy : x ≠ y) (P : G.Walk x y) (hp : P.IsPath) (long : 2 ≤ P.length)
    (B : Set V) (inside : ∀ b ∈ B, b ∈ P.support ∧ b ≠ x ∧ b ≠ y)
    (ind : ∀ b ∈ B, ∀ c ∈ B, ¬ P.toSubgraph.Adj b c)
    (disj : ∀ b ∈ B, ∀ c ∈ B, ∀ v, P.toSubgraph.Adj b v → P.toSubgraph.Adj c v → b = c)
    (f : V → V) (inv : Function.Involutive f)
    (ext : ∀ b ∈ B, f b ∉ P.support)
    (stay : ∀ a ∈ P.support, a ∉ B → f a = a)
    (join : ∀ b ∈ B, ∀ v, P.toSubgraph.Adj b v → G.Adj (f b) v)
    (D : V → V → Prop) (sym : ∀ ⦃u v⦄, D u v → D v u)
    (edge : ∀ ⦃u v⦄, D u v → G.Adj (f u) (f v))
    (clean : ∀ u ∈ STPin.Border P B, ∀ v ∈ P.support, ¬ D u v)
    (chord : ∀ u ∈ P.support, ∀ v ∈ P.support, D u v → u ∈ B ∨ v ∈ B)
    (cut : ∀ A : Set V, x ∉ A → y ∉ A → (∀ u ∈ A, ∀ v, D u v → v ∈ A) →
      Even {u | u ∈ A ∧ u ∈ P.support ∧ u ∉ STPin.Border P B}.ncard) :
    ∃ Q : G.Walk x y, Q.IsPath ∧ P.length < Q.length := by
  have nx : x ∉ B := fun h => (inside x h).2.1 rfl
  have ny : y ∉ B := fun h => (inside y h).2.2 rfl
  have fixed (b) (hb : b ∈ B) (v) (h : P.toSubgraph.Adj b v) : f v = v :=
    stay v (mem_support_of_adj_toSubgraph h.symm) (fun hv => ind b hb v hv h)
  have spine : ∀ ⦃u v⦄, P.toSubgraph.Adj u v → G.Adj (f u) (f v) := by
    intro u v h
    by_cases hu : u ∈ B
    · rw [fixed u hu v h]
      exact join u hu v h
    by_cases hv : v ∈ B
    · rw [fixed v hv u h.symm]
      exact (join v hv u h.symm).symm
    rw [stay u (mem_support_of_adj_toSubgraph h) hu,
      stay v (mem_support_of_adj_toSubgraph h.symm) hv]
    exact P.toSubgraph.adj_sub h
  let E := fun u v => D u v ∨ ∃ b ∈ B,
    (u = f b ∧ P.toSubgraph.Adj b v) ∨ (v = f b ∧ P.toSubgraph.Adj b u)
  have ss : ∀ ⦃u v⦄, E u v → E v u := by
    rintro a b (h | ⟨c,hc,h⟩)
    · exact Or.inl (sym h)
    · exact Or.inr ⟨c,hc,h.symm⟩
  have onpath (u) (hu : u ∈ P.support) (v) (hv : v ∈ P.support) (h : E u v) : D u v := by
    rcases h with h | ⟨b,hb,⟨rfl,_⟩|⟨rfl,_⟩⟩
    · exact h
    · exact (ext b hb hu).elim
    · exact (ext b hb hv).elim
  have usable : ∀ ⦃u v⦄, E u v → G.Adj (f u) (f v) ∧ ¬P.toSubgraph.Adj u v := by
    intro u v h
    refine ⟨?_,?_⟩
    · rcases h with h | ⟨b,hb,⟨rfl,h⟩|⟨rfl,h⟩⟩
      · exact edge h
      · rw [inv, fixed b hb v h]
        exact P.toSubgraph.adj_sub h
      · rw [inv, fixed b hb u h]
        exact (P.toSubgraph.adj_sub h).symm
    · intro hp'
      have uS := mem_support_of_adj_toSubgraph hp'
      have vS := mem_support_of_adj_toSubgraph hp'.symm
      have d := onpath u uS v vS h
      rcases chord u uS v vS d with hu|hv
      · exact clean v ⟨u,hu,hp'⟩ u uS (sym d)
      · exact clean u ⟨v,hv,hp'.symm⟩ v vS d
  have locked (b) (hb : b ∈ B) : STPin.Locked P E b := by
    intro a h v hv ha
    exact clean a ⟨b,hb,h⟩ v hv (onpath a (mem_support_of_adj_toSubgraph h.symm) v hv ha)
  refine st_relabel_gain xy P hp long f inv.injective (stay x P.start_mem_support nx)
    (stay y P.end_mem_support ny) spine E ss usable ?_ ?_ ?_
  · intro h
    exact (chord _ P.start_mem_support _ P.end_mem_support
      (onpath _ P.start_mem_support _ P.end_mem_support h)).elim nx ny
  · intro u hu v hv h
    exact (chord u hu v hv (onpath u hu v hv h)).imp (locked u) (locked v)
  · intro A ax ay cl
    have h1 := cut A ax ay (fun u hu v h => cl u hu v (Or.inl h))
    have h2 : Even (A ∩ STPin.Border P B).ncard := by
      apply st_paired_border xy P hp B inside disj A
      intro b hb u hu e v h
      have fb : f b ∈ A := cl u hu _ (Or.inr ⟨b,hb,Or.inr ⟨rfl,e⟩⟩)
      exact cl _ fb v (Or.inr ⟨b,hb,Or.inl ⟨rfl,h⟩⟩)
    let W := {u | u ∈ A ∧ u ∈ P.support ∧ u ∉ STPin.Border P B}
    have eq : {u | u ∈ A ∧ u ∈ P.support} = W ∪ (A ∩ STPin.Border P B) := by
      ext a
      constructor
      · intro ha
        by_cases h : a ∈ STPin.Border P B
        · exact Or.inr ⟨ha.1,h⟩
        · exact Or.inl ⟨ha.1,ha.2,h⟩
      · rintro (h|⟨ha,b,_,h⟩)
        · exact ⟨h.1,h.2.1⟩
        · exact ⟨ha,mem_support_of_adj_toSubgraph h.symm⟩
    have d : Disjoint W (A ∩ STPin.Border P B) :=
      Set.disjoint_left.mpr fun _ h g => h.2.2 g.2
    rw [eq,Set.ncard_union_eq d]
    exact h1.add h2
