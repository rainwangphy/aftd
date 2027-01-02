import AFTD.Prelude
import AFTD.Kb.Tcs.StPathDegrees
import AFTD.Kb.Tcs.StTwoRegularPath

/-!
# st_contact_patch

Topic: graphs   Node: 656f9b2e259e

Provenance: helper lemma. IN-4065, OP-3769, Conjecture 4 of arXiv:2612.21926. Reduction for st_crowded_triples in state/campaigns/revised_st_conjecture/ordered-cuts-4065.md. The fixed-end construction reuses the method in state/techniques/2026-12-29-op-4398-5.md.

Cut a nonempty matching of edges of a simple path with distinct endpoints. Assign each exposed vertex an adjacent vertex outside the path, each assigned vertex used twice. Suppose the original support is generated from the first endpoint by the retained edges and by joining exposed vertices with equal assignments. Then there is a longer simple path between the endpoints covering all original vertices.
-/

open SimpleGraph SimpleGraph.Walk
open scoped Classical

theorem st_contact_patch {V : Type*} [Fintype V] {G : SimpleGraph V} {x y : V}
    (xy : x ≠ y) (P : G.Walk x y) (hp : P.IsPath)
    (D : V → V → Prop) (f : V → V)
    (ds : ∀ {u v}, D u v → D v u)
    (sub : ∀ {u v}, D u v → P.toSubgraph.Adj u v)
    (uniq : ∀ {u v w}, D u v → D u w → v = w)
    (ne : ∃ u v, D u v)
    (fresh : ∀ u, (∃ v, D u v) → f u ∉ P.support ∧ G.Adj u (f u))
    (two : ∀ u, (∃ v, D u v) → {w | (∃ v, D w v) ∧ f w = f u}.ncard = 2)
    (conn : ∀ A : Set V, x ∈ A → (∀ u ∈ A, ∀ v, P.toSubgraph.Adj u v → ¬ D u v → v ∈ A) →
      (∀ u ∈ A, (∃ v, D u v) → ∀ w, (∃ v, D w v) → f u = f w → w ∈ A) →
      ∀ u ∈ P.support, u ∈ A) :
    ∃ Q : G.Walk x y, Q.IsPath ∧ P.length < Q.length ∧ ∀ u ∈ P.support, u ∈ Q.support := by
  let active (u : V) := ∃ v, D u v
  have onP (u : V) (h : active u) : u ∈ P.support := by
    obtain ⟨v, hv⟩ := h
    exact mem_support_of_adj_toSubgraph (sub hv)
  let U : Set V := {u | u ∈ P.support ∨ ∃ w, active w ∧ f w = u}
  let R (u v : V) := (P.toSubgraph.Adj u v ∧ ¬ D u v) ∨
    (active u ∧ f u = v) ∨ (active v ∧ f v = u)
  have rs (u v : V) : R u v → R v u := by
    rintro (⟨h, nd⟩ | h | h)
    · exact Or.inl ⟨h.symm, fun e => nd (ds e)⟩
    · exact Or.inr (Or.inr h)
    · exact Or.inr (Or.inl h)
  have rg (u v : V) : R u v → G.Adj u v := by
    rintro (⟨h, _⟩ | ⟨h, rfl⟩ | ⟨h, rfl⟩)
    · exact P.toSubgraph.adj_sub h
    · exact (fresh u h).2
    · exact (fresh v h).2.symm
  let H : SimpleGraph V := ⟨R, ⟨fun u v => rs u v⟩, ⟨fun u h => (rg u u h).ne rfl⟩⟩
  have le : H ≤ G := SimpleGraph.le_iff_adj.mpr rg
  have closed : ∀ u ∈ U, ∀ v, H.Adj u v → v ∈ U := by
    intro u _ v h
    change R u v at h
    rcases h with ⟨h, _⟩ | ⟨a, e⟩ | ⟨a, _⟩
    · exact Or.inl (mem_support_of_adj_toSubgraph h.symm)
    · exact Or.inr ⟨u, a, e⟩
    · exact Or.inl (onP v a)
  have deg : ∀ u ∈ U, {v | H.Adj u v}.ncard = if u = x ∨ u = y then 1 else 2 := by
    intro u hu
    rcases hu with h | ⟨w, hw, rfl⟩
    · let N : Set V := {v | P.toSubgraph.Adj u v}
      have old : N.ncard = if u = x ∨ u = y then 1 else 2 := st_path_degrees xy P hp u h
      have noBack (v : V) (hv : active v) (e : f v = u) : False :=
        (fresh v hv).1 (e.symm ▸ h)
      by_cases a : active u
      · obtain ⟨v, cut⟩ := (show ∃ v, D u v from a)
        have same : {z | H.Adj u z} = insert (f u) (N \ {v}) := by
          ext z
          change R u z ↔ z = f u ∨ P.toSubgraph.Adj u z ∧ z ≠ v
          constructor
          · rintro (⟨hz, nd⟩ | ⟨_, e⟩ | ⟨az, e⟩)
            · exact Or.inr ⟨hz, fun e => nd (e.symm ▸ cut)⟩
            · exact Or.inl e.symm
            · exact (noBack z az e).elim
          · rintro (e | ⟨hz, diff⟩)
            · exact Or.inr (Or.inl ⟨a, e.symm⟩)
            · exact Or.inl ⟨hz, fun dz => diff (uniq dz cut)⟩
        have out : f u ∉ N \ {v} := by
          intro m
          have adj : P.toSubgraph.Adj u (f u) := m.1
          exact (fresh u a).1 (mem_support_of_adj_toSubgraph adj.symm)
        have mem : v ∈ N := sub cut
        rw [same, Set.ncard_insert_of_notMem out, Set.ncard_sdiff_singleton_add_one mem]
        exact old
      · have same : {z | H.Adj u z} = N := by
          ext z
          change R u z ↔ P.toSubgraph.Adj u z
          constructor
          · rintro (⟨hz, _⟩ | ⟨b, _⟩ | ⟨az, e⟩)
            · exact hz
            · exact (a b).elim
            · exact (noBack z az e).elim
          · exact fun hz => Or.inl ⟨hz, fun dz => a ⟨z, dz⟩⟩
        rw [same]
        exact old
    · have out := (fresh w hw).1
      have off : ¬(f w = x ∨ f w = y) := by
        rintro (e | e)
        · exact out (by rw [e]; exact P.start_mem_support)
        · exact out (by rw [e]; exact P.end_mem_support)
      have same : {v | H.Adj (f w) v} = {v | active v ∧ f v = f w} := by
        ext v
        change R (f w) v ↔ active v ∧ f v = f w
        constructor
        · rintro (⟨hv, _⟩ | ⟨a, _⟩ | h)
          · exact (out (mem_support_of_adj_toSubgraph hv)).elim
          · exact (out (onP _ a)).elim
          · exact h
        · exact fun h => Or.inr (Or.inr h)
      rw [if_neg off, same]
      exact two w hw
  have reach : ∀ A : Set V, x ∈ A → (∀ u ∈ A, ∀ v, H.Adj u v → v ∈ A) → U ⊆ A := by
    intro A hx step
    have path : ∀ u ∈ P.support, u ∈ A := by
      refine conn A hx ?_ ?_
      · exact fun u hu v hv nd => step u hu v (Or.inl ⟨hv, nd⟩)
      · intro u hu au w aw eq
        have t := step u hu (f u) (Or.inr (Or.inl ⟨au, rfl⟩))
        exact step (f u) t w (Or.inr (Or.inr ⟨aw, eq.symm⟩))
    intro u hu
    rcases hu with h | ⟨w, aw, eq⟩
    · exact path u h
    · exact step w (path w (onP w aw)) u (Or.inr (Or.inl ⟨aw, eq⟩))
  obtain ⟨W, hw, cov⟩ := st_two_regular_path H xy U (Or.inl P.start_mem_support)
    (Or.inl P.end_mem_support) deg closed reach
  let Q := W.mapLe le
  have supp : Q.support = W.support := by
    change (W.mapLe le).support = W.support
    rw [support_mapLe_eq_support]
  have hq : Q.IsPath := by rw [isPath_def, supp]; exact hw.support_nodup
  have allU (u : V) (hu : u ∈ U) : u ∈ Q.support := by rw [supp]; exact cov u hu
  have allP (u : V) (hu : u ∈ P.support) : u ∈ Q.support := allU u (Or.inl hu)
  refine ⟨Q, hq, ?_, allP⟩
  obtain ⟨u, v, cut⟩ := ne
  have a : active u := ⟨v, cut⟩
  have strict : P.support.toFinset ⊂ Q.support.toFinset := by
    refine ⟨fun t ht => List.mem_toFinset.mpr (allP t (List.mem_toFinset.mp ht)), ?_⟩
    intro back
    have extra := allU (f u) (Or.inr ⟨u, a, rfl⟩)
    exact (fresh u a).1 (List.mem_toFinset.mp (back (List.mem_toFinset.mpr extra)))
  have h := Finset.card_lt_card strict
  rw [List.toFinset_card_of_nodup hp.support_nodup,
    List.toFinset_card_of_nodup hq.support_nodup, length_support, length_support] at h
  exact Nat.lt_of_succ_lt_succ h
