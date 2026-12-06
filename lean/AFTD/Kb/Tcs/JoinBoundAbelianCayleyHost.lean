import AFTD.Prelude
import AFTD.Kb.Tcs.IsAbelianCayleyHost

/-!
# join_bound_abelian_cayley_host

Topic: graphs   Node: ab65d3b6253e

Provenance: formalization of a published result. Source: arXiv:2611.38607 Theorem 3.1

If a simple graph G contains a clique C of size c >= 1 and an independent set Q of size q that are disjoint and completely joined, then every finite abelian Cayley host of G has cardinality at least (c + 1) * q.
-/

/-- The Join Bound: a clique of size c completely joined to an independent set of size q forces host order at least (c + 1) * q. -/
theorem join_bound_abelian_cayley_host {V : Type*} (G : SimpleGraph V) (C Q : Finset V) (c q : ℕ) (hc : 1 ≤ c) (hC_clique : G.IsClique (C : Set V)) (hC_card : C.card = c) (hQ_indep : G.IsIndepSet (Q : Set V)) (hQ_card : Q.card = q) (hdisj : Disjoint C Q) (h_join : ∀ u ∈ C, ∀ v ∈ Q, G.Adj u v) (A : Type*) [AddCommGroup A] [Fintype A] (hA : is_abelian_cayley_host G A) : (c + 1) * q ≤ Fintype.card A := by
  obtain ⟨S, ⟨e⟩⟩ := hA
  rcases Nat.eq_zero_or_pos q with hq | hq
  · rw [hq, Nat.mul_zero]; exact Nat.zero_le _
  have hQne : Q.Nonempty := Finset.card_pos.mp (by rw [hQ_card]; exact hq)
  obtain ⟨v₀, hv₀⟩ := hQne
  -- adjacency in the additive Cayley graph, in terms of the connection set
  have key : ∀ x y : A, (SimpleGraph.addCayley S).Adj x y ↔ x ≠ y ∧ ((∃ g ∈ S, x + g = y) ∨ (∃ g ∈ S, y + g = x)) :=
    fun x y => SimpleGraph.fromRel_adj _ x y
  -- D = S ∪ (-S) is the "differences realising an edge" set
  set D : Set A := {d | ∃ g ∈ S, d = g ∨ d = -g} with hDdef
  have hDneg : ∀ d : A, d ∈ D → -d ∈ D := by
    intro d hd
    obtain ⟨g, hgS, hg | hg⟩ := hd
    · exact ⟨g, hgS, Or.inr (by rw [hg])⟩
    · exact ⟨g, hgS, Or.inl (by rw [hg]; simp)⟩
  have adjD : ∀ x y : A, (SimpleGraph.addCayley S).Adj x y ↔ x ≠ y ∧ y - x ∈ D := by
    intro x y
    rw [key x y]
    constructor
    · rintro ⟨hne, ⟨g, hgS, hg⟩ | ⟨g, hgS, hg⟩⟩
      · exact ⟨hne, g, hgS, Or.inl (by rw [← hg]; abel)⟩
      · exact ⟨hne, g, hgS, Or.inr (by rw [← hg]; abel)⟩
    · rintro ⟨hne, g, hgS, hg | hg⟩
      · exact ⟨hne, Or.inl ⟨g, hgS, by rw [← hg]; abel⟩⟩
      · have h1 : g = -(y - x) := by rw [hg]; abel
        exact ⟨hne, Or.inr ⟨g, hgS, by rw [h1]; abel⟩⟩
  have hCl : ∀ u : ↥C, ∀ w : ↥C, u ≠ w → (SimpleGraph.addCayley S).Adj (e (u : V)) (e (w : V)) := by
    intro u w hne
    exact (e.map_rel_iff).mpr (hC_clique u.2 w.2 (fun h => hne (Subtype.ext h)))
  have hCD : ∀ u : ↥C, ∀ w : ↥C, u ≠ w → e (w : V) - e (u : V) ∈ D := by
    intro u w hne
    exact ((adjD _ _).mp (hCl u w hne)).2
  have hQn : ∀ v : ↥Q, ∀ w : ↥Q, v ≠ w → ¬ (SimpleGraph.addCayley S).Adj (e (v : V)) (e (w : V)) := by
    intro v w hne hadj
    exact hQ_indep v.2 w.2 (fun h => hne (Subtype.ext h)) ((e.map_rel_iff).mp hadj)
  have hQD : ∀ v : ↥Q, ∀ w : ↥Q, v ≠ w → e (w : V) - e (v : V) ∉ D := by
    intro v w hne hd
    refine hQn v w hne ((adjD _ _).mpr ⟨?_, hd⟩)
    intro h
    exact hne (Subtype.ext (e.injective h))
  have hJ : ∀ u : ↥C, ∀ v : ↥Q, (SimpleGraph.addCayley S).Adj (e (u : V)) (e (v : V)) := by
    intro u v
    exact (e.map_rel_iff).mpr (h_join u.1 u.2 v.1 v.2)
  have hJD : ∀ u : ↥C, ∀ v : ↥Q, e (v : V) - e (u : V) ∈ D := by
    intro u v
    exact ((adjD _ _).mp (hJ u v)).2
  -- the injection (v, s) ↦ e v + (e s - e v₀) together with v ↦ e v
  have hinj : Function.Injective (fun p : Option ↥C × ↥Q => match p.1 with
      | none => e ((p.2 : ↥Q) : V)
      | some s => e ((p.2 : ↥Q) : V) + (e (s : V) - e v₀)) := by
    rintro ⟨o1, v1⟩ ⟨o2, v2⟩ h
    rcases o1 with _ | s1 <;> rcases o2 with _ | s2
    · simp only at h
      have hvv : v1 = v2 := Subtype.ext (e.injective h)
      rw [hvv]
    · simp only at h
      by_cases hvv : v1 = v2
      · subst hvv
        have h1 : e (s2 : V) = e v₀ := by
          have h' : e (v1 : V) = e (v1 : V) + (e (s2 : V) - e v₀) := h
          have h2 : e (s2 : V) - e v₀ = 0 := by
            have h3 : e (v1 : V) + (e (s2 : V) - e v₀) = e (v1 : V) + 0 := by
              rw [add_zero]; exact h'.symm
            exact add_left_cancel h3
          exact sub_eq_zero.mp h2
        have hval : (s2 : V) = v₀ := e.injective h1
        exact absurd (hval ▸ hv₀) (Finset.disjoint_left.mp hdisj s2.2)
      · exfalso
        have heq : e (v2 : V) - e (v1 : V) = e v₀ - e (s2 : V) := by
          rw [h]; abel
        have hd : e (v2 : V) - e (v1 : V) ∈ D := by
          rw [heq]
          exact hJD s2 ⟨v₀, hv₀⟩
        exact hQD v1 v2 hvv hd
    · simp only at h
      by_cases hvv : v1 = v2
      · subst hvv
        have h1 : e (s1 : V) = e v₀ := by
          have h2 : e (s1 : V) - e v₀ = 0 := by
            have h3 : e (v1 : V) + (e (s1 : V) - e v₀) = e (v1 : V) + 0 := by
              rw [add_zero]; exact h
            exact add_left_cancel h3
          exact sub_eq_zero.mp h2
        have hval : (s1 : V) = v₀ := e.injective h1
        exact absurd (hval ▸ hv₀) (Finset.disjoint_left.mp hdisj s1.2)
      · exfalso
        have heq : e (v2 : V) - e (v1 : V) = e (s1 : V) - e v₀ := by
          rw [← h]; abel
        have hd : e (v2 : V) - e (v1 : V) ∈ D := by
          rw [heq]
          have := hDneg _ (hJD s1 ⟨v₀, hv₀⟩)
          rwa [neg_sub] at this
        exact hQD v1 v2 hvv hd
    · simp only at h
      by_cases hss : s1 = s2
      · subst hss
        have : e (v1 : V) = e (v2 : V) := by
          have h2 : e (v1 : V) + (e (s1 : V) - e v₀) = e (v2 : V) + (e (s1 : V) - e v₀) := h
          exact add_right_cancel h2
        have hvv : v1 = v2 := Subtype.ext (e.injective this)
        rw [hvv]
      · exfalso
        by_cases hvv : v1 = v2
        · subst hvv
          have h2 : e (s1 : V) - e v₀ = e (s2 : V) - e v₀ := add_left_cancel h
          have h3 : e (s1 : V) = e (s2 : V) := sub_left_inj.mp h2
          exact hss (Subtype.ext (e.injective h3))
        · have heq : e (v2 : V) - e (v1 : V) = e (s1 : V) - e (s2 : V) := by
            have h2 : e (v2 : V) = e (v1 : V) + (e (s1 : V) - e v₀) - (e (s2 : V) - e v₀) := by
              rw [h]; abel
            rw [h2]; abel
          have hd : e (v2 : V) - e (v1 : V) ∈ D := by
            rw [heq]
            have := hDneg _ (hCD s1 s2 hss)
            rwa [neg_sub] at this
          exact hQD v1 v2 hvv hd
  have hmain : Fintype.card (Option ↥C × ↥Q) ≤ Fintype.card A :=
    Fintype.card_le_of_injective _ hinj
  rw [Fintype.card_prod, Fintype.card_option, Fintype.card_coe, hC_card, Fintype.card_coe, hQ_card] at hmain
  exact hmain
