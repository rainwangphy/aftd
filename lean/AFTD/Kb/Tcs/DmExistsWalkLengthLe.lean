import AFTD.Prelude
import AFTD.Kb.Tcs.DirectedMultigraph
import AFTD.Kb.Tcs.IsDirectedWalk

/-!
# dm_exists_walk_length_le

Topic: combinatorics   Node: edad13803c34

Provenance: helper lemma. arXiv:2612.05172, Lemma 5.1 (proof)

In a strongly connected directed multigraph G on a finite vertex set V, between any two vertices u and v there exists a directed walk of length at most |V| - 1.
-/

def dm_exists_walk_length_le_end {V E : Type*} (G : DirectedMultigraph V E) : List E → V → V
  | [], u => u
  | e :: p, _ => dm_exists_walk_length_le_end G p (G.tgt e)

@[simp] lemma dm_exists_walk_length_le_end_nil {V E : Type*} (G : DirectedMultigraph V E) (u : V) :
    dm_exists_walk_length_le_end G [] u = u := rfl
@[simp] lemma dm_exists_walk_length_le_end_cons {V E : Type*} (G : DirectedMultigraph V E) (e : E) (p : List E) (u : V) :
    dm_exists_walk_length_le_end G (e :: p) u = dm_exists_walk_length_le_end G p (G.tgt e) := rfl

lemma dm_exists_walk_length_le_append {V E : Type*} (G : DirectedMultigraph V E)
    {u w v : V} {p q : List E}
    (hp : IsDirectedWalk G u w p) (hq : IsDirectedWalk G w v q) :
    IsDirectedWalk G u v (p ++ q) := by
  induction hp with
  | nil => simpa using hq
  | cons e p' hsrc htgt htail ih =>
      simp only [List.cons_append]
      exact IsDirectedWalk.cons e (p' ++ q) hsrc htgt (ih hq)

lemma dm_exists_walk_length_le_take {V E : Type*} (G : DirectedMultigraph V E)
    {u v : V} {p : List E} (h : IsDirectedWalk G u v p) :
    ∀ i, i ≤ p.length → IsDirectedWalk G u (dm_exists_walk_length_le_end G (p.take i) u) (p.take i) := by
  induction h with
  | nil v =>
      intro i hi
      have hz : i = 0 := by simp at hi; omega
      subst hz; exact IsDirectedWalk.nil v
  | cons e p' hsrc htgt htail ih =>
      intro i hi
      cases i with
      | zero => exact IsDirectedWalk.nil _
      | succ k =>
          rw [List.take_succ_cons, dm_exists_walk_length_le_end_cons, htgt]
          exact IsDirectedWalk.cons e (p'.take k) hsrc htgt (ih k (by simp only [List.length_cons] at hi; omega))

lemma dm_exists_walk_length_le_drop {V E : Type*} (G : DirectedMultigraph V E)
    {u v : V} {p : List E} (h : IsDirectedWalk G u v p) :
    ∀ i, i ≤ p.length → IsDirectedWalk G (dm_exists_walk_length_le_end G (p.take i) u) v (p.drop i) := by
  induction h with
  | nil v =>
      intro i hi
      have hz : i = 0 := by simp at hi; omega
      subst hz; exact IsDirectedWalk.nil v
  | cons e p' hsrc htgt htail ih =>
      intro i hi
      cases i with
      | zero => exact IsDirectedWalk.cons e p' hsrc htgt htail
      | succ k =>
          rw [List.drop_succ_cons, List.take_succ_cons, dm_exists_walk_length_le_end_cons, htgt]
          exact ih k (by simp only [List.length_cons] at hi; omega)

def dm_exists_walk_length_le_trace {V E : Type*} (G : DirectedMultigraph V E) (p : List E) (u : V) : List V :=
  (List.range (p.length + 1)).map (fun i => dm_exists_walk_length_le_end G (p.take i) u)

lemma dm_exists_walk_length_le_trace_length {V E : Type*} (G : DirectedMultigraph V E) (p : List E) (u : V) :
    (dm_exists_walk_length_le_trace G p u).length = p.length + 1 := by
  simp [dm_exists_walk_length_le_trace]

lemma dm_exists_walk_length_le_trace_getElem {V E : Type*} (G : DirectedMultigraph V E) (p : List E) (u : V)
    (i : ℕ) (hi : i < (dm_exists_walk_length_le_trace G p u).length) :
    (dm_exists_walk_length_le_trace G p u)[i] = dm_exists_walk_length_le_end G (p.take i) u := by
  have hi' : i < (List.range (p.length + 1)).length := by
    simpa [dm_exists_walk_length_le_trace, List.length_map] using hi
  simp only [dm_exists_walk_length_le_trace, List.getElem_map, List.getElem_range hi']

lemma dm_exists_walk_length_le_cycle_cut {V E : Type*} [Fintype V] (G : DirectedMultigraph V E)
    {u v : V} {p : List E} (h : IsDirectedWalk G u v p)
    (hlen : Fintype.card V ≤ p.length) :
    ∃ q, IsDirectedWalk G u v q ∧ q.length < p.length := by
  have hTlen : (dm_exists_walk_length_le_trace G p u).length = p.length + 1 :=
    dm_exists_walk_length_le_trace_length G p u
  have hnlen : ¬ (dm_exists_walk_length_le_trace G p u).Nodup := by
    intro hnd
    have := hnd.length_le_card
    rw [hTlen] at this
    omega
  rw [List.nodup_iff_getElem?_ne_getElem?] at hnlen
  push Not at hnlen
  obtain ⟨i, j, hij, hj, heq⟩ := hnlen
  have hi_lt : i < (dm_exists_walk_length_le_trace G p u).length := by omega
  have hjp : j ≤ p.length := by omega
  have hip : i ≤ p.length := by omega
  have hTij : (dm_exists_walk_length_le_trace G p u)[i] = (dm_exists_walk_length_le_trace G p u)[j] := by
    have h1 := List.getElem?_eq_getElem (l := dm_exists_walk_length_le_trace G p u) hi_lt
    have h2 := List.getElem?_eq_getElem (l := dm_exists_walk_length_le_trace G p u) hj
    rw [h1, h2] at heq
    exact Option.some.inj heq
  have hend : dm_exists_walk_length_le_end G (p.take i) u = dm_exists_walk_length_le_end G (p.take j) u := by
    rw [← dm_exists_walk_length_le_trace_getElem G p u i hi_lt,
        ← dm_exists_walk_length_le_trace_getElem G p u j hj, hTij]
  refine ⟨p.take i ++ p.drop j, ?_, ?_⟩
  · have htake := dm_exists_walk_length_le_take G h i hip
    have hdrop := dm_exists_walk_length_le_drop G h j hjp
    rw [hend] at htake
    exact dm_exists_walk_length_le_append G htake hdrop
  · rw [List.length_append, List.length_take, List.length_drop, Nat.min_eq_left hip]
    omega

/-- In a strongly connected directed multigraph on a finite vertex set, between any two vertices there is a directed walk of length at most |V| - 1. -/
lemma dm_exists_walk_length_le {V E : Type*} [Fintype V]
    (G : DirectedMultigraph V E)
    (hconn : ∀ u v : V, ∃ p : List E, IsDirectedWalk G u v p) (u v : V) :
    ∃ p : List E, IsDirectedWalk G u v p ∧ p.length ≤ Fintype.card V - 1 := by
  obtain ⟨p0, hp0⟩ := hconn u v
  have key : ∀ n, ∀ (p : List E), p.length = n → IsDirectedWalk G u v p →
      ∃ q, IsDirectedWalk G u v q ∧ q.length ≤ Fintype.card V - 1 := by
    intro n
    induction n using Nat.strong_induction_on with
    | _ n ih =>
      intro p hlen hp
      by_cases hle : p.length ≤ Fintype.card V - 1
      · exact ⟨p, hp, hle⟩
      · have hge : Fintype.card V ≤ p.length := by omega
        obtain ⟨q, hq, hqlen⟩ := dm_exists_walk_length_le_cycle_cut G hp hge
        exact ih q.length (by omega) q rfl hq
  exact key p0.length p0 rfl hp0
