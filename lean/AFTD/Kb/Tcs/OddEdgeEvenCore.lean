import AFTD.Prelude

/-!
# odd_edge_even_core

Topic: graphs   Node: 9fab99667c41

Provenance: helper lemma. GH-8 submitted by @jowicoff, https://joshuawicoff.com/strong-odd-planar/StrongOdd-Planar-192-v1.0.pdf §4. Auxiliary for [6] Proposition 1.4, first part, https://korandi.org/docs/misc/setsgraphsnumbers/setsgraphsnumbers41.pdf#page=4 .

A connected finite simple graph of even order has an edge selection of odd degree at every vertex. The remaining edges admit a depth function that differs across each such edge, with at most one remaining lower neighbor at every vertex.
-/

open Finset in
theorem odd_edge_forest_parity {V : Type*} [Fintype V] (G : SimpleGraph V)
    [DecidableRel G.Adj] (d : V → ℕ) (p : V → V) (S : Finset V)
    (par : ∀ x ∈ S, G.Adj x (p x) ∧ d (p x) < d x) :
    ∃ f : Sym2 V → Bool,
      (∀ x ∈ S, Odd ((G.neighborFinset x).filter fun y => f s(x,y) = true).card) ∧
      (∀ x y, f s(x,y) = false → (x ∈ S ∧ y = p x) ∨ (y ∈ S ∧ x = p y)) := by
  classical
  induction S using Finset.induction_on_min_value d with
  | empty => exact ⟨fun _ => true, by simp⟩
  | insert a S ha hmin ih =>
    obtain ⟨f, ho, hf⟩ := ih (fun x hx => par x (mem_insert_of_mem hx))
    obtain ⟨adj, down⟩ := par a (mem_insert_self _ _)
    have hp : p a ∉ S := fun h => (not_le_of_gt down) (hmin _ h)
    have keep (x y : V) (h : f s(x,y) = false) :
        (x ∈ insert a S ∧ y = p x) ∨ (y ∈ insert a S ∧ x = p y) := by
      rcases hf x y h with ⟨hx,e⟩ | ⟨hy,e⟩
      · exact Or.inl ⟨mem_insert_of_mem hx,e⟩
      · exact Or.inr ⟨mem_insert_of_mem hy,e⟩
    by_cases good : Odd ((G.neighborFinset a).filter fun y => f s(a,y) = true).card
    · refine ⟨f, ?_, keep⟩
      intro x hx
      rcases mem_insert.mp hx with rfl | h
      · exact good
      · exact ho _ h
    have onEdge : f s(a,p a) = true := by
      cases h : f s(a,p a) with
      | true => rfl
      | false => exact ((hf _ _ h).elim (fun t => ha t.1) (fun t => hp t.1)).elim
    let g : Sym2 V → Bool := fun e => if e = s(a,p a) then false else f e
    refine ⟨g, ?_, ?_⟩
    · intro x hx
      rcases mem_insert.mp hx with e | h
      · subst x
        have cut : ((G.neighborFinset a).filter fun y => g s(a,y) = true) =
            ((G.neighborFinset a).filter fun y => f s(a,y) = true).erase (p a) := by
          ext y
          by_cases he : y = p a
          · subst y
            simp [g]
          · have ne : s(a,y) ≠ s(a,p a) := fun eq => he (Sym2.congr_right.mp eq)
            have val : g s(a,y) = f s(a,y) := if_neg ne
            rw [mem_filter, mem_erase, mem_filter, val]
            simp [he]
        have hm : p a ∈ ((G.neighborFinset a).filter fun y => f s(a,y) = true) :=
          mem_filter.mpr ⟨(G.mem_neighborFinset _ _).mpr adj, onEdge⟩
        rw [cut]
        rw [← card_erase_add_one hm, Nat.odd_add_one, not_not] at good
        exact good
      · have same : ((G.neighborFinset x).filter fun y => g s(x,y) = true) =
            ((G.neighborFinset x).filter fun y => f s(x,y) = true) := by
          apply filter_congr
          intro y _
          have ne : s(x,y) ≠ s(a,p a) := by
            intro eq
            rcases Sym2.eq_iff.mp eq with t | t
            · exact ha (t.1 ▸ h)
            · exact hp (t.1 ▸ h)
          have val : g s(x,y) = f s(x,y) := if_neg ne
          rw [val]
        rw [same]
        exact ho x h
    · intro x y h
      by_cases eq : s(x,y) = s(a,p a)
      · rcases Sym2.eq_iff.mp eq with ⟨e,t⟩ | ⟨e,t⟩
        · exact Or.inl ⟨mem_insert.mpr (Or.inl e), t.trans (congrArg p e.symm)⟩
        · exact Or.inr ⟨mem_insert.mpr (Or.inl t), e.trans (congrArg p t.symm)⟩
      · have val : g s(x,y) = f s(x,y) := if_neg eq
        exact keep x y (val.symm.trans h)

open Finset in
theorem odd_edge_root_parity {V : Type*} [Fintype V] (G : SimpleGraph V)
    [DecidableRel G.Adj] (even : Even (Fintype.card V)) (r : V) (f : Sym2 V → Bool)
    (other : ∀ v, v ≠ r → Odd ((G.neighborFinset v).filter fun w => f s(v,w) = true).card) :
    ∀ v, Odd ((G.neighborFinset v).filter fun w => f s(v,w) = true).card := by
  classical
  let H : SimpleGraph V := {
    Adj := fun x y => G.Adj x y ∧ f s(x,y) = true
    symm := ⟨fun x y h => ⟨h.1.symm, by rw [Sym2.eq_swap]; exact h.2⟩⟩
    loopless := ⟨fun _ h => h.1.ne rfl⟩ }
  let _ : DecidableRel H.Adj := fun _ _ => Classical.propDecidable _
  have count (x : V) :
      H.degree x = ((G.neighborFinset x).filter fun y => f s(x,y) = true).card := by
    rw [← H.card_neighborFinset_eq_degree]
    apply congrArg Finset.card
    ext y
    simp only [mem_filter, SimpleGraph.mem_neighborFinset, H]
  intro v
  by_cases hv : v = r
  · subst v
    by_contra bad
    have eq : (univ.filter fun x => Odd (H.degree x)) = univ.erase r := by
      ext x
      simp only [mem_filter_univ, mem_erase, mem_univ, and_true, count]
      refine ⟨fun h e => ?_, other x⟩
      subst x
      exact bad h
    have he := H.even_card_odd_degree_vertices
    rw [eq] at he
    rw [← Finset.card_univ, ← card_erase_add_one (mem_univ r), Nat.even_add_one] at even
    exact even he
  · exact other v hv

open Finset in
theorem odd_edge_even_core {V : Type*} [Fintype V] (G : SimpleGraph V)
    [DecidableRel G.Adj] (conn : G.Connected) (even : Even (Fintype.card V)) :
    ∃ (f : Sym2 V → Bool) (d : V → ℕ),
      (∀ v, Odd ((G.neighborFinset v).filter fun w => f s(v,w) = true).card) ∧
      (∀ v w, G.Adj v w → f s(v,w) = false → d v ≠ d w) ∧
      (∀ v w u, G.Adj v w → G.Adj v u → f s(v,w) = false → f s(v,u) = false →
        d w < d v → d u < d v → w = u) := by
  classical
  obtain ⟨r⟩ := conn.nonempty
  let d : V → ℕ := fun v => G.dist v r
  have pred (v : V) : ∃ y, v ≠ r → G.Adj v y ∧ d y < d v := by
    obtain ⟨q,hq⟩ := conn.exists_walk_length_eq_dist v r
    refine ⟨q.snd, fun hv => ⟨q.adj_snd (SimpleGraph.Walk.not_nil_of_ne hv), ?_⟩⟩
    have h := SimpleGraph.dist_le q.tail
    rw [SimpleGraph.Walk.length_tail, hq] at h
    exact lt_of_le_of_lt h (Nat.sub_lt (conn.pos_dist_of_ne hv) (by decide))
  choose p hp using pred
  have par (v : V) (hv : v ∈ univ.erase r) : G.Adj v (p v) ∧ d (p v) < d v :=
    hp v (mem_erase.mp hv).1
  obtain ⟨f,ho,hf⟩ := odd_edge_forest_parity G d p (univ.erase r) par
  have lower (v w : V) (h : f s(v,w) = false) :
      (w = p v ∧ d w < d v) ∨ (v = p w ∧ d v < d w) := by
    rcases hf v w h with ⟨hv,e⟩ | ⟨hw,e⟩
    · exact Or.inl ⟨e, by rw [e]; exact (par v hv).2⟩
    · exact Or.inr ⟨e, by rw [e]; exact (par w hw).2⟩
  have unique (v w : V) (h : f s(v,w) = false) (lt : d w < d v) : w = p v :=
    (lower v w h).elim And.left (fun t => (lt_asymm lt t.2).elim)
  refine ⟨f,d,odd_edge_root_parity G even r f ?_,?_,?_⟩
  · exact fun v hv => ho v (mem_erase.mpr ⟨hv,mem_univ _⟩)
  · intro v w _ h
    exact (lower v w h).elim (fun t => t.2.ne') (fun t => t.2.ne)
  · intro v w u _ _ hw hu lw lu
    exact (unique v w hw lw).trans (unique v u hu lu).symm
