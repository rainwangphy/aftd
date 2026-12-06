import AFTD.Prelude

/-!
# interval_coloring_order_eleven_span_fifteen_exists

Topic: graphs   Node: bc3e9f7ef011

Provenance: helper lemma. arXiv:2612.05310, Theorem 1.2

There exists a simple graph on eleven vertices that admits an interval 15-coloring.
-/

private def interval_coloring_order_eleven_span_fifteen_exists_missing : Finset (Fin 11 × Fin 11) :=
  {(0,6),(0,7),(1,5),(4,5),(4,6),(4,7),(4,8),(4,9),(4,10),(5,10)}

private def interval_coloring_order_eleven_span_fifteen_exists_G : SimpleGraph (Fin 11) where
  Adj i j := i ≠ j ∧ (i,j) ∉ interval_coloring_order_eleven_span_fifteen_exists_missing ∧ (j,i) ∉ interval_coloring_order_eleven_span_fifteen_exists_missing
  symm := by
    constructor
    intro i j h
    exact ⟨h.1.symm, h.2.2, h.2.1⟩
  loopless := by
    constructor
    intro i h
    exact h.1 rfl

private instance interval_coloring_order_eleven_span_fifteen_exists_G_decidableRel :
    DecidableRel interval_coloring_order_eleven_span_fifteen_exists_G.Adj := by
  intro i j
  dsimp [interval_coloring_order_eleven_span_fifteen_exists_G]
  infer_instance

private def interval_coloring_order_eleven_span_fifteen_exists_colorVal : ℕ → ℕ → ℕ
  | 0, 1 => 13
  | 0, 2 => 10
  | 0, 3 => 11
  | 0, 4 => 14
  | 0, 5 => 7
  | 0, 8 => 9
  | 0, 9 => 12
  | 0, 10 => 8
  | 1, 2 => 14
  | 1, 3 => 12
  | 1, 4 => 15
  | 1, 6 => 9
  | 1, 7 => 8
  | 1, 8 => 7
  | 1, 9 => 11
  | 1, 10 => 10
  | 2, 3 => 9
  | 2, 4 => 12
  | 2, 5 => 8
  | 2, 6 => 6
  | 2, 7 => 7
  | 2, 8 => 5
  | 2, 9 => 13
  | 2, 10 => 11
  | 3, 4 => 13
  | 3, 5 => 5
  | 3, 6 => 8
  | 3, 7 => 4
  | 3, 8 => 6
  | 3, 9 => 10
  | 3, 10 => 7
  | 5, 6 => 4
  | 5, 7 => 2
  | 5, 8 => 3
  | 5, 9 => 6
  | 6, 7 => 3
  | 6, 8 => 2
  | 6, 9 => 7
  | 6, 10 => 5
  | 7, 8 => 1
  | 7, 9 => 5
  | 7, 10 => 6
  | 8, 9 => 8
  | 8, 10 => 4
  | 9, 10 => 9
  | _, _ => 0

private def interval_coloring_order_eleven_span_fifteen_exists_colorPair (i j : Fin 11) : ℕ :=
  interval_coloring_order_eleven_span_fifteen_exists_colorVal (min i.val j.val) (max i.val j.val)

private lemma interval_coloring_order_eleven_span_fifteen_exists_colorPair_comm (i j : Fin 11) :
    interval_coloring_order_eleven_span_fifteen_exists_colorPair i j =
      interval_coloring_order_eleven_span_fifteen_exists_colorPair j i := by
  simp [interval_coloring_order_eleven_span_fifteen_exists_colorPair, min_comm, max_comm]

private def interval_coloring_order_eleven_span_fifteen_exists_colorSym : Sym2 (Fin 11) → ℕ :=
  Sym2.lift ⟨interval_coloring_order_eleven_span_fifteen_exists_colorPair,
    interval_coloring_order_eleven_span_fifteen_exists_colorPair_comm⟩

private def interval_coloring_order_eleven_span_fifteen_exists_c
    (e : interval_coloring_order_eleven_span_fifteen_exists_G.edgeSet) : ℕ :=
  interval_coloring_order_eleven_span_fifteen_exists_colorSym e.1

private lemma interval_coloring_order_eleven_span_fifteen_exists_c_mk (v u : Fin 11)
    (h : interval_coloring_order_eleven_span_fifteen_exists_G.Adj v u) :
    interval_coloring_order_eleven_span_fifteen_exists_c ⟨s(v,u), h⟩ =
      interval_coloring_order_eleven_span_fifteen_exists_colorPair v u := by
  simp [interval_coloring_order_eleven_span_fifteen_exists_c,
    interval_coloring_order_eleven_span_fifteen_exists_colorSym, Sym2.lift_mk]

private lemma interval_coloring_order_eleven_span_fifteen_exists_c_mk_mem (v u : Fin 11)
    (h : s(v,u) ∈ interval_coloring_order_eleven_span_fifteen_exists_G.edgeSet) :
    interval_coloring_order_eleven_span_fifteen_exists_c ⟨s(v,u), h⟩ =
      interval_coloring_order_eleven_span_fifteen_exists_colorPair v u := by
  exact interval_coloring_order_eleven_span_fifteen_exists_c_mk v u
    ((SimpleGraph.mem_edgeSet interval_coloring_order_eleven_span_fifteen_exists_G).mp h)

private lemma interval_coloring_order_eleven_span_fifteen_exists_proper_at_vertex :
    ∀ (v u w : Fin 11),
      interval_coloring_order_eleven_span_fifteen_exists_G.Adj v u →
      interval_coloring_order_eleven_span_fifteen_exists_G.Adj v w → u ≠ w →
      interval_coloring_order_eleven_span_fifteen_exists_colorPair v u ≠
        interval_coloring_order_eleven_span_fifteen_exists_colorPair v w := by
  decide

private lemma interval_coloring_order_eleven_span_fifteen_exists_proper :
    ∀ ⦃e₁ e₂ : interval_coloring_order_eleven_span_fifteen_exists_G.edgeSet⦄,
      interval_coloring_order_eleven_span_fifteen_exists_G.lineGraph.Adj e₁ e₂ →
      interval_coloring_order_eleven_span_fifteen_exists_c e₁ ≠
        interval_coloring_order_eleven_span_fifteen_exists_c e₂ := by
  intro e₁ e₂ h
  rcases h with ⟨hne, x, hx1, hx2⟩
  have hx1' : x ∈ (e₁.1 : Sym2 (Fin 11)) := hx1
  have hx2' : x ∈ (e₂.1 : Sym2 (Fin 11)) := hx2
  obtain ⟨u, hu⟩ := Sym2.mem_iff_exists.mp hx1'
  obtain ⟨w, hw⟩ := Sym2.mem_iff_exists.mp hx2'
  have h1 : interval_coloring_order_eleven_span_fifteen_exists_G.Adj x u := by
    have hmem : s(x,u) ∈ interval_coloring_order_eleven_span_fifteen_exists_G.edgeSet := by
      simpa [hu] using e₁.2
    simpa using (SimpleGraph.mem_edgeSet interval_coloring_order_eleven_span_fifteen_exists_G).mp hmem
  have h2 : interval_coloring_order_eleven_span_fifteen_exists_G.Adj x w := by
    have hmem : s(x,w) ∈ interval_coloring_order_eleven_span_fifteen_exists_G.edgeSet := by
      simpa [hw] using e₂.2
    simpa using (SimpleGraph.mem_edgeSet interval_coloring_order_eleven_span_fifteen_exists_G).mp hmem
  have huw : u ≠ w := by
    intro huw
    apply hne
    apply Subtype.ext
    rw [hu, hw, huw]
  have hc1 : interval_coloring_order_eleven_span_fifteen_exists_c e₁ =
      interval_coloring_order_eleven_span_fifteen_exists_colorPair x u := by
    rw [show e₁ = ⟨s(x,u), by simpa [hu] using e₁.2⟩ by
      apply Subtype.ext
      exact hu]
    exact interval_coloring_order_eleven_span_fifteen_exists_c_mk x u _
  have hc2 : interval_coloring_order_eleven_span_fifteen_exists_c e₂ =
      interval_coloring_order_eleven_span_fifteen_exists_colorPair x w := by
    rw [show e₂ = ⟨s(x,w), by simpa [hw] using e₂.2⟩ by
      apply Subtype.ext
      exact hw]
    exact interval_coloring_order_eleven_span_fifteen_exists_c_mk x w _
  rw [hc1, hc2]
  exact interval_coloring_order_eleven_span_fifteen_exists_proper_at_vertex x u w h1 h2 huw

private lemma interval_coloring_order_eleven_span_fifteen_exists_color_bounds_pair :
    ∀ (v u : Fin 11),
      interval_coloring_order_eleven_span_fifteen_exists_G.Adj v u →
      1 ≤ interval_coloring_order_eleven_span_fifteen_exists_colorPair v u ∧
        interval_coloring_order_eleven_span_fifteen_exists_colorPair v u ≤ 15 := by
  decide

private lemma interval_coloring_order_eleven_span_fifteen_exists_color_bounds
    (e : interval_coloring_order_eleven_span_fifteen_exists_G.edgeSet) :
    interval_coloring_order_eleven_span_fifteen_exists_c e ∈ Set.Icc 1 15 := by
  obtain ⟨z, hz⟩ := e
  induction z using Sym2.ind with
  | h v u =>
    rw [interval_coloring_order_eleven_span_fifteen_exists_c_mk_mem]
    exact interval_coloring_order_eleven_span_fifteen_exists_color_bounds_pair v u
      ((SimpleGraph.mem_edgeSet interval_coloring_order_eleven_span_fifteen_exists_G).mp hz)

private lemma interval_coloring_order_eleven_span_fifteen_exists_range :
    Set.range interval_coloring_order_eleven_span_fifteen_exists_c = Set.Icc 1 15 := by
  ext k
  constructor
  · rintro ⟨e, rfl⟩
    exact interval_coloring_order_eleven_span_fifteen_exists_color_bounds e
  · intro hk
    rw [Set.mem_Icc] at hk
    rcases hk with ⟨hk1, hk2⟩
    interval_cases k
    · exact ⟨⟨s(7,8), by decide⟩, by rw [interval_coloring_order_eleven_span_fifteen_exists_c_mk_mem]; decide⟩
    · exact ⟨⟨s(5,7), by decide⟩, by rw [interval_coloring_order_eleven_span_fifteen_exists_c_mk_mem]; decide⟩
    · exact ⟨⟨s(5,8), by decide⟩, by rw [interval_coloring_order_eleven_span_fifteen_exists_c_mk_mem]; decide⟩
    · exact ⟨⟨s(5,6), by decide⟩, by rw [interval_coloring_order_eleven_span_fifteen_exists_c_mk_mem]; decide⟩
    · exact ⟨⟨s(2,8), by decide⟩, by rw [interval_coloring_order_eleven_span_fifteen_exists_c_mk_mem]; decide⟩
    · exact ⟨⟨s(2,6), by decide⟩, by rw [interval_coloring_order_eleven_span_fifteen_exists_c_mk_mem]; decide⟩
    · exact ⟨⟨s(0,5), by decide⟩, by rw [interval_coloring_order_eleven_span_fifteen_exists_c_mk_mem]; decide⟩
    · exact ⟨⟨s(0,10), by decide⟩, by rw [interval_coloring_order_eleven_span_fifteen_exists_c_mk_mem]; decide⟩
    · exact ⟨⟨s(0,8), by decide⟩, by rw [interval_coloring_order_eleven_span_fifteen_exists_c_mk_mem]; decide⟩
    · exact ⟨⟨s(0,2), by decide⟩, by rw [interval_coloring_order_eleven_span_fifteen_exists_c_mk_mem]; decide⟩
    · exact ⟨⟨s(2,10), by decide⟩, by rw [interval_coloring_order_eleven_span_fifteen_exists_c_mk_mem]; decide⟩
    · exact ⟨⟨s(0,9), by decide⟩, by rw [interval_coloring_order_eleven_span_fifteen_exists_c_mk_mem]; decide⟩
    · exact ⟨⟨s(0,1), by decide⟩, by rw [interval_coloring_order_eleven_span_fifteen_exists_c_mk_mem]; decide⟩
    · exact ⟨⟨s(0,4), by decide⟩, by rw [interval_coloring_order_eleven_span_fifteen_exists_c_mk_mem]; decide⟩
    · exact ⟨⟨s(1,4), by decide⟩, by rw [interval_coloring_order_eleven_span_fifteen_exists_c_mk_mem]; decide⟩

private lemma interval_coloring_order_eleven_span_fifteen_exists_mem_incident (v : Fin 11) (k : ℕ) :
    k ∈ { interval_coloring_order_eleven_span_fifteen_exists_c ⟨s(v,u), h⟩ |
        (u : Fin 11) (h : interval_coloring_order_eleven_span_fifteen_exists_G.Adj v u) } ↔
      ∃ u : Fin 11,
        interval_coloring_order_eleven_span_fifteen_exists_G.Adj v u ∧
          interval_coloring_order_eleven_span_fifteen_exists_colorPair v u = k := by
  constructor
  · rintro ⟨u, h, rfl⟩
    exact ⟨u, h, by rw [interval_coloring_order_eleven_span_fifteen_exists_c_mk]⟩
  · rintro ⟨u, h, hc⟩
    exact ⟨u, h, by rw [interval_coloring_order_eleven_span_fifteen_exists_c_mk]; exact hc⟩

private lemma interval_coloring_order_eleven_span_fifteen_exists_interval_of (v : Fin 11) (a b : ℕ)
    (hbound : ∀ u : Fin 11,
      interval_coloring_order_eleven_span_fifteen_exists_G.Adj v u →
      a ≤ interval_coloring_order_eleven_span_fifteen_exists_colorPair v u ∧
        interval_coloring_order_eleven_span_fifteen_exists_colorPair v u ≤ b)
    (hcover : ∀ k : ℕ, a ≤ k → k ≤ b → ∃ u : Fin 11,
      interval_coloring_order_eleven_span_fifteen_exists_G.Adj v u ∧
        interval_coloring_order_eleven_span_fifteen_exists_colorPair v u = k) :
    { interval_coloring_order_eleven_span_fifteen_exists_c ⟨s(v,u), h⟩ |
        (u : Fin 11) (h : interval_coloring_order_eleven_span_fifteen_exists_G.Adj v u) } =
      Set.Icc a b := by
  ext k
  rw [interval_coloring_order_eleven_span_fifteen_exists_mem_incident, Set.mem_Icc]
  constructor
  · rintro ⟨u, hu, hk⟩
    rw [← hk]
    exact hbound u hu
  · rintro ⟨ha, hb⟩
    exact hcover k ha hb

private lemma interval_coloring_order_eleven_span_fifteen_exists_interval_0 :
    { interval_coloring_order_eleven_span_fifteen_exists_c ⟨s(0,u), h⟩ |
        (u : Fin 11) (h : interval_coloring_order_eleven_span_fifteen_exists_G.Adj (0:Fin 11) u) } =
      Set.Icc 7 14 := by
  apply interval_coloring_order_eleven_span_fifteen_exists_interval_of
  · decide
  · intro k ha hb; interval_cases k <;> decide

private lemma interval_coloring_order_eleven_span_fifteen_exists_interval_1 :
    { interval_coloring_order_eleven_span_fifteen_exists_c ⟨s(1,u), h⟩ |
        (u : Fin 11) (h : interval_coloring_order_eleven_span_fifteen_exists_G.Adj (1:Fin 11) u) } =
      Set.Icc 7 15 := by
  apply interval_coloring_order_eleven_span_fifteen_exists_interval_of
  · decide
  · intro k ha hb; interval_cases k <;> decide

private lemma interval_coloring_order_eleven_span_fifteen_exists_interval_2 :
    { interval_coloring_order_eleven_span_fifteen_exists_c ⟨s(2,u), h⟩ |
        (u : Fin 11) (h : interval_coloring_order_eleven_span_fifteen_exists_G.Adj (2:Fin 11) u) } =
      Set.Icc 5 14 := by
  apply interval_coloring_order_eleven_span_fifteen_exists_interval_of
  · decide
  · intro k ha hb; interval_cases k <;> decide

private lemma interval_coloring_order_eleven_span_fifteen_exists_interval_3 :
    { interval_coloring_order_eleven_span_fifteen_exists_c ⟨s(3,u), h⟩ |
        (u : Fin 11) (h : interval_coloring_order_eleven_span_fifteen_exists_G.Adj (3:Fin 11) u) } =
      Set.Icc 4 13 := by
  apply interval_coloring_order_eleven_span_fifteen_exists_interval_of
  · decide
  · intro k ha hb; interval_cases k <;> decide

private lemma interval_coloring_order_eleven_span_fifteen_exists_interval_4 :
    { interval_coloring_order_eleven_span_fifteen_exists_c ⟨s(4,u), h⟩ |
        (u : Fin 11) (h : interval_coloring_order_eleven_span_fifteen_exists_G.Adj (4:Fin 11) u) } =
      Set.Icc 12 15 := by
  apply interval_coloring_order_eleven_span_fifteen_exists_interval_of
  · decide
  · intro k ha hb; interval_cases k <;> decide

private lemma interval_coloring_order_eleven_span_fifteen_exists_interval_5 :
    { interval_coloring_order_eleven_span_fifteen_exists_c ⟨s(5,u), h⟩ |
        (u : Fin 11) (h : interval_coloring_order_eleven_span_fifteen_exists_G.Adj (5:Fin 11) u) } =
      Set.Icc 2 8 := by
  apply interval_coloring_order_eleven_span_fifteen_exists_interval_of
  · decide
  · intro k ha hb; interval_cases k <;> decide

private lemma interval_coloring_order_eleven_span_fifteen_exists_interval_6 :
    { interval_coloring_order_eleven_span_fifteen_exists_c ⟨s(6,u), h⟩ |
        (u : Fin 11) (h : interval_coloring_order_eleven_span_fifteen_exists_G.Adj (6:Fin 11) u) } =
      Set.Icc 2 9 := by
  apply interval_coloring_order_eleven_span_fifteen_exists_interval_of
  · decide
  · intro k ha hb; interval_cases k <;> decide

private lemma interval_coloring_order_eleven_span_fifteen_exists_interval_7 :
    { interval_coloring_order_eleven_span_fifteen_exists_c ⟨s(7,u), h⟩ |
        (u : Fin 11) (h : interval_coloring_order_eleven_span_fifteen_exists_G.Adj (7:Fin 11) u) } =
      Set.Icc 1 8 := by
  apply interval_coloring_order_eleven_span_fifteen_exists_interval_of
  · decide
  · intro k ha hb; interval_cases k <;> decide

private lemma interval_coloring_order_eleven_span_fifteen_exists_interval_8 :
    { interval_coloring_order_eleven_span_fifteen_exists_c ⟨s(8,u), h⟩ |
        (u : Fin 11) (h : interval_coloring_order_eleven_span_fifteen_exists_G.Adj (8:Fin 11) u) } =
      Set.Icc 1 9 := by
  apply interval_coloring_order_eleven_span_fifteen_exists_interval_of
  · decide
  · intro k ha hb; interval_cases k <;> decide

private lemma interval_coloring_order_eleven_span_fifteen_exists_interval_9 :
    { interval_coloring_order_eleven_span_fifteen_exists_c ⟨s(9,u), h⟩ |
        (u : Fin 11) (h : interval_coloring_order_eleven_span_fifteen_exists_G.Adj (9:Fin 11) u) } =
      Set.Icc 5 13 := by
  apply interval_coloring_order_eleven_span_fifteen_exists_interval_of
  · decide
  · intro k ha hb; interval_cases k <;> decide

private lemma interval_coloring_order_eleven_span_fifteen_exists_interval_10 :
    { interval_coloring_order_eleven_span_fifteen_exists_c ⟨s(10,u), h⟩ |
        (u : Fin 11) (h : interval_coloring_order_eleven_span_fifteen_exists_G.Adj (10:Fin 11) u) } =
      Set.Icc 4 11 := by
  apply interval_coloring_order_eleven_span_fifteen_exists_interval_of
  · decide
  · intro k ha hb; interval_cases k <;> decide

/-- Existence of an interval-colorable simple graph on 11 vertices with span 15. -/
theorem interval_coloring_order_eleven_span_fifteen_exists :
    ∃ (G : SimpleGraph (Fin 11)),
      ∃ c : G.edgeSet → ℕ,
        (∀ ⦃e₁ e₂ : G.edgeSet⦄, G.lineGraph.Adj e₁ e₂ → c e₁ ≠ c e₂) ∧
        Set.range c = Set.Icc 1 15 ∧
        ∀ v : Fin 11, (G.neighborSet v).Nonempty → ∃ a b : ℕ, { c ⟨s(v, u), h⟩ | (u : Fin 11) (h : G.Adj v u) } = Set.Icc a b := by
  refine ⟨interval_coloring_order_eleven_span_fifteen_exists_G,
          interval_coloring_order_eleven_span_fifteen_exists_c,
          interval_coloring_order_eleven_span_fifteen_exists_proper,
          interval_coloring_order_eleven_span_fifteen_exists_range, ?_⟩
  intro v _
  fin_cases v
  · exact ⟨7, 14, interval_coloring_order_eleven_span_fifteen_exists_interval_0⟩
  · exact ⟨7, 15, interval_coloring_order_eleven_span_fifteen_exists_interval_1⟩
  · exact ⟨5, 14, interval_coloring_order_eleven_span_fifteen_exists_interval_2⟩
  · exact ⟨4, 13, interval_coloring_order_eleven_span_fifteen_exists_interval_3⟩
  · exact ⟨12, 15, interval_coloring_order_eleven_span_fifteen_exists_interval_4⟩
  · exact ⟨2, 8, interval_coloring_order_eleven_span_fifteen_exists_interval_5⟩
  · exact ⟨2, 9, interval_coloring_order_eleven_span_fifteen_exists_interval_6⟩
  · exact ⟨1, 8, interval_coloring_order_eleven_span_fifteen_exists_interval_7⟩
  · exact ⟨1, 9, interval_coloring_order_eleven_span_fifteen_exists_interval_8⟩
  · exact ⟨5, 13, interval_coloring_order_eleven_span_fifteen_exists_interval_9⟩
  · exact ⟨4, 11, interval_coloring_order_eleven_span_fifteen_exists_interval_10⟩
