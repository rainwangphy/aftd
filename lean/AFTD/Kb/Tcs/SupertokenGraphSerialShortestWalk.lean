import AFTD.Prelude
import AFTD.Kb.Tcs.SupertokenGraph
import AFTD.Kb.Tcs.G

/-!
# supertoken_graph_serial_shortest_walk

Topic: graphs   Node: dc1ec4d41eea

Provenance: helper lemma. Structural reduction for the odd-cycle diameter conjecture, arXiv:2611.06275, Conjecture 4.5 (OP-1169).

On any connected base graph, if initially at most one site is full and every final site has spare capacity, there is a labelled supertoken walk whose length equals the sum of the individual shortest distances.
-/

open Finset SimpleGraph
namespace OddTokenRoute
private abbrev load {V : Type*} [DecidableEq V] {k : ℕ} (x : Fin k → V) (v : V) :=
  (univ.filter (fun i => x i = v)).card
private abbrev St (V : Type*) [DecidableEq V] (k s : ℕ) :=
  {x : Fin k → V // ∀ v, load x v ≤ s}

private theorem updated {V : Type*} [DecidableEq V] {k : ℕ} (x : Fin k → V)
    (i : Fin k) (w v : V) :
    load (Function.update x i w) v + (if x i = v then 1 else 0) =
    load x v + (if w = v then 1 else 0) := by
  classical
  unfold load
  simp only [card_filter]
  rw [← insert_erase (mem_univ i) (s := (univ : Finset (Fin k)))]
  simp only [sum_insert, notMem_erase, not_false_eq_true, Function.update_self]
  have he : ∀ j ∈ (univ : Finset (Fin k)).erase i,
      (if Function.update x i w j = v then 1 else 0 : ℕ) =
      (if x j = v then 1 else 0) := by
    intro j hj
    rw [Function.update_of_ne (ne_of_mem_erase hj)]
  rw [sum_congr rfl he]
  omega

private theorem walkOne {V : Type*} [DecidableEq V] {G : SimpleGraph V}
    {k s : ℕ} (x : St V k s) (i : Fin k) {w : V}
    (p : G.Walk (x.val i) w)
    (free : ∀ v, v ≠ x.val i → load x.val v < s) :
    ∃ (y : St V k s) (q : (supertoken_graph G k s).Walk x y),
      y.val = Function.update x.val i w ∧ q.length = p.length := by
  classical
  let atV (v : V) : St V k s := ⟨Function.update x.val i v, by
    intro z
    have h := updated x.val i v z
    split_ifs at h with ha hb hb <;>
      first | omega | exact x.property z | (have := x.property z; omega) |
        (have := free z (Ne.symm ha); omega)⟩
  let hom : G →g supertoken_graph G k s := {
    toFun := atV
    map_rel' := by
      intro u v huv
      refine ⟨i, ?_, ?_⟩
      · simpa [atV] using huv
      · intro j hj
        simp [atV, Function.update_of_ne hj] }
  have start : hom (x.val i) = x := by
    apply Subtype.ext
    change Function.update x.val i (x.val i) = x.val
    exact Function.update_eq_self i x.val
  refine ⟨_, (p.map hom).copy start rfl, rfl, ?_⟩
  simp

end OddTokenRoute

namespace OddTokenRoute
private theorem serial {V : Type*} [DecidableEq V] {G : SimpleGraph V}
    (hc : G.Connected) {k s : ℕ} (y : St V k s) (hy : ∀ v, load y.val v < s)
    (x : St V k s) (hx : ∀ u v, s ≤ load x.val u → s ≤ load x.val v → u = v) :
    ∃ q : (supertoken_graph G k s).Walk x y,
      q.length = ∑ i, G.dist (x.val i) (y.val i) := by
  classical
  by_cases eqxy : x = y
  · subst x
    exact ⟨.nil, by simp⟩
  have hn : ∃ i, x.val i ≠ y.val i := by
    by_contra! h
    exact eqxy (Subtype.ext (funext h))
  have pick : ∃ i, x.val i ≠ y.val i ∧ ∀ v, v ≠ x.val i → load x.val v < s := by
    by_cases hf : ∃ u, s ≤ load x.val u
    · obtain ⟨u,hu⟩ := hf
      obtain ⟨i,hi,hn⟩ := exists_mem_notMem_of_card_lt_card ((hy u).trans_le hu)
      simp only [mem_filter, mem_univ, true_and] at hi hn
      exact ⟨i, fun h => hn (h ▸ hi), fun v h => lt_of_not_ge fun hv => h ((hx v u hv hu).trans hi.symm)⟩
    · push_neg at hf
      obtain ⟨i,hi⟩ := hn
      exact ⟨i,hi,fun v _ => hf v⟩
  obtain ⟨i,hi,free⟩ := pick
  obtain ⟨p,hp⟩ := hc.exists_walk_length_eq_dist (x.val i) (y.val i)
  obtain ⟨z,q,hz,hq⟩ := walkOne x i p free
  have hzfree (v : V) (hv : v ≠ y.val i) : load z.val v < s := by
    rw [hz]
    have hh := updated x.val i (y.val i) v
    simp only [if_neg (Ne.symm hv), Nat.add_zero] at hh
    by_cases hvx : x.val i = v
    · rw [if_pos hvx] at hh
      have := x.property v
      omega
    · rw [if_neg hvx,Nat.add_zero] at hh
      exact hh ▸ free v (Ne.symm hvx)
  have single : ∀ a b, s ≤ load z.val a → s ≤ load z.val b → a = b := by
    intro a b ha hb
    have eqt (c : V) (h : s ≤ load z.val c) : c = y.val i :=
      by_contra fun ne => (Nat.not_le_of_lt (hzfree c ne)) h
    exact (eqt a ha).trans (eqt b hb).symm
  obtain ⟨r,hr⟩ := serial hc y hy z single
  refine ⟨q.append r, ?_⟩
  rw [Walk.length_append, hq, hp, hr, hz]
  rw [← insert_erase (mem_univ i) (s := (univ : Finset (Fin k)))]
  simp only [sum_insert, notMem_erase, not_false_eq_true, Function.update_self, dist_self,
    zero_add]
  congr 1
  apply sum_congr rfl
  intro j hj
  rw [Function.update_of_ne (ne_of_mem_erase hj)]
termination_by (univ.filter (fun j => x.val j ≠ y.val j)).card
decreasing_by
  apply card_lt_card
  apply ssubset_iff_subset_ne.mpr
  constructor
  · intro j hj
    simp only [mem_filter, mem_univ, true_and] at hj ⊢
    rw [hz] at hj
    by_cases hh : j = i
    · subst j
      simp at hj
    · simpa [Function.update_of_ne hh] using hj
  · intro hh
    have hmem : i ∈ univ.filter (fun j => x.val j ≠ y.val j) := by simpa using hi
    rw [← hh] at hmem
    simpa [hz] using hmem

end OddTokenRoute

theorem supertoken_graph_serial_shortest_walk {V : Type*} [DecidableEq V] (G : SimpleGraph V)
    (hG : G.Connected) {k s : ℕ}
    (x y : {f : Fin k → V // ∀ v, (Finset.univ.filter (fun i => f i = v)).card ≤ s})
    (hx : ∀ u v, s ≤ (Finset.univ.filter (fun i => x.val i = u)).card →
      s ≤ (Finset.univ.filter (fun i => x.val i = v)).card → u = v)
    (hy : ∀ v, (Finset.univ.filter (fun i => y.val i = v)).card < s) :
    ∃ p : (supertoken_graph G k s).Walk x y,
      p.length = ∑ i, G.dist (x.val i) (y.val i) := by
  exact OddTokenRoute.serial hG y hy x hx
