import AFTD.Prelude
import AFTD.Kb.Tcs.HasNeighborLocatingColoring

/-!
# neighbor_locating_five_local_bound

Topic: graphs   Node: a607ac247c37

Provenance: helper lemma. Local version of the complementary-pair counting argument of arXiv:2612.25442, Proposition 4. Only the indexed vertices need the common-neighbor property.

In a graph with a neighbor-locating five-coloring, let a finite set of vertices be indexed injectively by W. Suppose every two nonadjacent indexed vertices have a common neighbor in the graph, including when they are equal. Then W has at most forty elements.
-/

theorem neighbor_locating_five_local_bound
    {V W : Type*} [Fintype W] (G : SimpleGraph V)
    (f : W → V) (hf : Function.Injective f)
    (hc : ∀ u v, ¬ G.Adj (f u) (f v) →
      ∃ z, G.Adj (f u) z ∧ G.Adj (f v) z)
    (h : has_neighbor_locating_coloring G 5) : Fintype.card W ≤ 40 := by
  classical
  obtain ⟨C, hC⟩ := h
  let D (w : W) := C '' G.neighborSet (f w)
  have absent (w : W) : C (f w) ∉ D w := by
    rintro ⟨z,hz,he⟩
    exact C.valid hz he.symm
  let code (p : W × Bool × Bool) : Fin 5 × Set (Fin 5) :=
    (C (f p.1), {i | if i = C (f p.1) then p.2.2 = true else
      (i ∈ D p.1 ↔ p.2.1 = true)})
  have hi : Function.Injective code := by
    rintro ⟨u,b,t⟩ ⟨v,d,s⟩ he
    have hu : C (f u) = C (f v) := congrArg Prod.fst he
    have hall (i : Fin 5) :
        (if i = C (f u) then t = true else (i ∈ D u ↔ b = true)) ↔
        (if i = C (f v) then s = true else (i ∈ D v ↔ d = true)) :=
      Set.ext_iff.mp (congrArg Prod.snd he) i
    obtain ⟨z,zu,zv⟩ := hc u v (fun h => C.valid h hu)
    have hzu : C z ∈ D u := ⟨z,zu,rfl⟩
    have hzv : C z ∈ D v := ⟨z,zv,rfl⟩
    have hb := hall (C z)
    rw [if_neg (C.valid zu).symm, if_neg (C.valid zv).symm] at hb
    have bd : b = d := by
      cases b <;> cases d <;> simp [hzu, hzv] at hb ⊢
    subst d
    have ht := hall (C (f u))
    rw [if_pos rfl, if_pos hu] at ht
    have ts : t = s := by cases t <;> cases s <;> simp at ht ⊢
    subst s
    have heq : D u = D v := by
      ext i
      by_cases hi : i = C (f u)
      · subst i
        exact iff_of_false (absent u) (by rw [hu]; exact absent v)
      have he' := hall i
      rw [if_neg hi, if_neg (by rwa [← hu])] at he'
      cases b
      · apply not_iff_not.mp
        simpa using he'
      · simpa using he'
    have huv : u = v := hf (hC hu heq)
    subst v
    rfl
  have hb := Fintype.card_le_of_injective code hi
  simp only [Fintype.card_prod, Fintype.card_bool, Fintype.card_set, Fintype.card_fin] at hb
  omega
