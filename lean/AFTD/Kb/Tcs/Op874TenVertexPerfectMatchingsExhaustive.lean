import AFTD.Prelude

/-!
# op874_ten_vertex_perfect_matchings_exhaustive

Topic: graphs   Node: 980869eb29e1

Provenance: helper lemma. Finite obstruction to a strict matching-cut shortcut for OP-874, experiments 43520 and 43523.

For the graph on vertices 0 through 9 with edges (0,1),(0,2),(0,4),(1,6),(1,8),(2,3),(2,4),(3,6),(3,8),(4,5),(5,7),(5,9),(6,7),(7,9),(8,9), the perfect matchings are exactly the seven pairings (01,23,45,67,89), (01,24,36,57,89), (01,24,38,59,67), (02,16,38,45,79), (02,18,36,45,79), (04,16,23,57,89), and (04,18,23,59,67). The displayed statement asserts that every perfect matching is one of these seven, represented by the displayed partition table.
-/

theorem op874_ten_vertex_perfect_matchings_exhaustive :
  let L : Fin 15 → Fin 10 := ![0,0,0,1,1,2,2,3,3,4,5,5,6,7,8]
  let R : Fin 15 → Fin 10 := ![1,2,4,6,8,3,4,6,8,5,7,9,7,9,9]
  let part : Fin 7 → Fin 10 → Fin 5 := ![![0,0,1,1,2,2,3,3,4,4],![0,0,1,2,1,3,2,3,4,4],![0,0,1,2,1,3,4,4,2,3],![0,1,0,2,3,3,1,4,2,4],![0,1,0,2,3,3,2,4,1,4],![0,1,2,2,0,3,1,3,4,4],![0,1,2,2,0,3,4,4,1,3]]
  ∀ M : Finset (Fin 15),
    (∀ v : Fin 10, (M.filter fun e => L e = v ∨ R e = v).card = 1) →
    ∃ i : Fin 7, ∀ e : Fin 15, e ∈ M ↔ part i (L e) = part i (R e) := by
  intro L R part M hyp
  classical
  have uniq : ∀ (v : Fin 10) (a b : Fin 15),
      a ∈ M → (L a = v ∨ R a = v) → b ∈ M → (L b = v ∨ R b = v) → a = b := by
    intro v a b ha hinca hb hincb
    have hle : (M.filter (fun e => L e = v ∨ R e = v)).card ≤ 1 := le_of_eq (hyp v)
    exact (Finset.card_le_one.mp hle) a (by rw [Finset.mem_filter]; exact ⟨ha, hinca⟩)
        b (by rw [Finset.mem_filter]; exact ⟨hb, hincb⟩)
  let pick : Fin 10 → Fin 15 := fun v => (Finset.card_eq_one.mp (hyp v)).choose
  have hpick : ∀ v, M.filter (fun e => L e = v ∨ R e = v) = {pick v} :=
    fun v => (Finset.card_eq_one.mp (hyp v)).choose_spec
  have mem_pick : ∀ v, pick v ∈ M := by
    intro v
    have h : pick v ∈ M.filter (fun e => L e = v ∨ R e = v) := by
      rw [hpick v]; exact Finset.mem_singleton_self _
    exact (Finset.mem_filter.mp h).1
  have pick_inc : ∀ v, L (pick v) = v ∨ R (pick v) = v := by
    intro v
    have h : pick v ∈ M.filter (fun e => L e = v ∨ R e = v) := by
      rw [hpick v]; exact Finset.mem_singleton_self _
    exact (Finset.mem_filter.mp h).2
  have mem_iff : ∀ e : Fin 15, (e ∈ M ↔ pick (L e) = e) := by
    intro e; constructor
    · intro he
      have h : e ∈ M.filter (fun e' => L e' = L e ∨ R e' = L e) := by
        rw [Finset.mem_filter]; exact ⟨he, Or.inl rfl⟩
      rw [hpick (L e)] at h
      exact (Finset.mem_singleton.mp h).symm
    · intro h
      have h2 : pick (L e) ∈ M := mem_pick (L e)
      rwa [h] at h2
  have mem_iff_R : ∀ e : Fin 15, (e ∈ M ↔ pick (R e) = e) := by
    intro e; constructor
    · intro he
      have h : e ∈ M.filter (fun e' => L e' = R e ∨ R e' = R e) := by
        rw [Finset.mem_filter]; exact ⟨he, Or.inr rfl⟩
      rw [hpick (R e)] at h
      exact (Finset.mem_singleton.mp h).symm
    · intro h
      have h2 : pick (R e) ∈ M := mem_pick (R e)
      rwa [h] at h2
  have mem_of_pick : ∀ (v : Fin 10) (e : Fin 15), pick v = e → (L e = v ∨ R e = v) → e ∈ M := by
    intro v e hp hinc
    rcases hinc with h | h
    · exact (mem_iff e).mpr (by rw [h]; exact hp)
    · exact (mem_iff_R e).mpr (by rw [h]; exact hp)
  have not_mem_of_cov : ∀ (v : Fin 10) (e' e : Fin 15),
      e ∈ M → (L e = v ∨ R e = v) → e' ≠ e → (L e' = v ∨ R e' = v) → e' ∉ M := by
    intro v e' e he hinc hene hinc' hmem
    exact hene (uniq v e' e hmem hinc' he hinc)
  have no_extra : ∀ (S : Finset (Fin 15)), S ⊆ M →
      (∀ v : Fin 10, (S.filter (fun e => L e = v ∨ R e = v)).card = 1) → M = S := by
    intro S hSM hS
    apply Finset.Subset.antisymm ?_ hSM
    intro e he
    obtain ⟨s, hs⟩ := Finset.card_eq_one.mp (hS (L e))
    have hsf : s ∈ S.filter (fun e' => L e' = L e ∨ R e' = L e) := by
      rw [hs]; exact Finset.mem_singleton_self s
    have hsM : s ∈ M := hSM (Finset.mem_filter.mp hsf).1
    have hsinc : L s = L e ∨ R s = L e := (Finset.mem_filter.mp hsf).2
    have heinc : L e = L e ∨ R e = L e := Or.inl rfl
    have hes : e = s := uniq (L e) e s he heinc hsM hsinc
    rw [hes]; exact (Finset.mem_filter.mp hsf).1
  let incE : Fin 10 → Finset (Fin 15) := fun v => Finset.univ.filter (fun c => L c = v ∨ R c = v)
  have mem_incE : ∀ (v : Fin 10) (c : Fin 15), (c ∈ incE v ↔ (L c = v ∨ R c = v)) := by
    intro v c; simp [incE]
  have cE0 : incE 0 = {0,1,2} := by simp only [incE]; decide
  have cE1 : incE 1 = {0,3,4} := by simp only [incE]; decide
  have cE2 : incE 2 = {1,5,6} := by simp only [incE]; decide
  have cE3 : incE 3 = {5,7,8} := by simp only [incE]; decide
  have cE4 : incE 4 = {2,6,9} := by simp only [incE]; decide
  have cE5 : incE 5 = {9,10,11} := by simp only [incE]; decide
  have cE6 : incE 6 = {3,7,12} := by simp only [incE]; decide
  have cE7 : incE 7 = {10,12,13} := by simp only [incE]; decide
  have cE8 : incE 8 = {4,8,14} := by simp only [incE]; decide
  have cE9 : incE 9 = {11,13,14} := by simp only [incE]; decide
  have force : ∀ (v : Fin 10) (e0 : Fin 15) (cands : Finset (Fin 15)),
      incE v = cands → e0 ∈ cands →
      (∀ c ∈ cands, c ≠ e0 → c ∉ M) → pick v = e0 := by
    intro v e0 cands hce he0 hexcl
    by_contra hne
    have hpv : pick v ∈ incE v := (mem_incE v (pick v)).mpr (pick_inc v)
    rw [hce] at hpv
    exact hexcl (pick v) hpv hne (mem_pick v)
  have notmem_all : ∀ (v : Fin 10), (∀ c ∈ incE v, c ∉ M) → False := by
    intro v hall
    exact hall (pick v) ((mem_incE v (pick v)).mpr (pick_inc v)) (mem_pick v)
  have excl3 : ∀ (a b e0 : Fin 15), a ∉ M → b ∉ M →
      (∀ c ∈ ({a,b,e0} : Finset (Fin 15)), c ≠ e0 → c ∉ M) := by
    intro a b e0 exa exb c hc hne
    simp at hc
    rcases hc with rfl | rfl | rfl
    · exact exa
    · exact exb
    · exact fun _ => hne rfl
  have hp0 : pick 0 = 0 ∨ pick 0 = 1 ∨ pick 0 = 2 := by
    have h : pick 0 ∈ incE 0 := (mem_incE 0 (pick 0)).mpr (pick_inc 0)
    rw [cE0] at h
    simpa using h
  rcases hp0 with h0 | h0 | h0
  · have e0M : (0 : Fin 15) ∈ M := mem_of_pick 0 0 h0 (by decide)
    have ex1 : (1 : Fin 15) ∉ M := not_mem_of_cov 0 1 0 e0M (by decide) (by decide) (by decide)
    by_cases h5 : (5 : Fin 15) ∈ M
    · have ex2 : (2 : Fin 15) ∉ M := not_mem_of_cov 0 2 0 e0M (by decide) (by decide) (by decide)
      have ex6 : (6 : Fin 15) ∉ M := not_mem_of_cov 2 6 5 h5 (by decide) (by decide) (by decide)
      have hpk9 : pick 4 = 9 := force 4 9 {2,6,9} cE4 (by decide) (excl3 2 6 9 ex2 ex6)
      have e9M : (9 : Fin 15) ∈ M := mem_of_pick 4 9 hpk9 (by decide)
      have ex3 : (3 : Fin 15) ∉ M := not_mem_of_cov 1 3 0 e0M (by decide) (by decide) (by decide)
      have ex7 : (7 : Fin 15) ∉ M := not_mem_of_cov 3 7 5 h5 (by decide) (by decide) (by decide)
      have hpk12 : pick 6 = 12 := force 6 12 {3,7,12} cE6 (by decide) (excl3 3 7 12 ex3 ex7)
      have e12M : (12 : Fin 15) ∈ M := mem_of_pick 6 12 hpk12 (by decide)
      have ex4 : (4 : Fin 15) ∉ M := not_mem_of_cov 1 4 0 e0M (by decide) (by decide) (by decide)
      have ex8 : (8 : Fin 15) ∉ M := not_mem_of_cov 3 8 5 h5 (by decide) (by decide) (by decide)
      have hpk14 : pick 8 = 14 := force 8 14 {4,8,14} cE8 (by decide) (excl3 4 8 14 ex4 ex8)
      have e14M : (14 : Fin 15) ∈ M := mem_of_pick 8 14 hpk14 (by decide)
      refine ⟨0, ?_⟩
      have hM : M = ({0,5,9,12,14} : Finset (Fin 15)) :=
        no_extra _ (by intro x hx; simp at hx; rcases hx with rfl|rfl|rfl|rfl|rfl <;> assumption) (by decide)
      rw [hM]; decide
    · have hpk6 : pick 2 = 6 := force 2 6 {1,5,6} cE2 (by decide) (excl3 1 5 6 ex1 h5)
      have e6M : (6 : Fin 15) ∈ M := mem_of_pick 2 6 hpk6 (by decide)
      by_cases h7 : (7 : Fin 15) ∈ M
      · have ex8 : (8 : Fin 15) ∉ M := not_mem_of_cov 3 8 7 h7 (by decide) (by decide) (by decide)
        have hpk7 : pick 3 = 7 := force 3 7 {5,8,7} (by rw [cE3]; decide) (by decide) (excl3 5 8 7 h5 ex8)
        have e7M : (7 : Fin 15) ∈ M := mem_of_pick 3 7 hpk7 (by decide)
        have ex9 : (9 : Fin 15) ∉ M := not_mem_of_cov 4 9 6 e6M (by decide) (by decide) (by decide)
        by_cases h10 : (10 : Fin 15) ∈ M
        · have ex11 : (11 : Fin 15) ∉ M := not_mem_of_cov 5 11 10 h10 (by decide) (by decide) (by decide)
          have hpk10 : pick 5 = 10 := force 5 10 {9,11,10} (by rw [cE5]; decide) (by decide) (excl3 9 11 10 ex9 ex11)
          have e10M : (10 : Fin 15) ∈ M := mem_of_pick 5 10 hpk10 (by decide)
          have ex4 : (4 : Fin 15) ∉ M := not_mem_of_cov 1 4 0 e0M (by decide) (by decide) (by decide)
          have hpk14 : pick 8 = 14 := force 8 14 {4,8,14} cE8 (by decide) (excl3 4 8 14 ex4 ex8)
          have e14M : (14 : Fin 15) ∈ M := mem_of_pick 8 14 hpk14 (by decide)
          refine ⟨1, ?_⟩
          have hM : M = ({0,6,7,10,14} : Finset (Fin 15)) :=
            no_extra _ (by intro x hx; simp at hx; rcases hx with rfl|rfl|rfl|rfl|rfl <;> assumption) (by decide)
          rw [hM]; decide
        · have hpk11 : pick 5 = 11 := force 5 11 {9,10,11} cE5 (by decide) (excl3 9 10 11 ex9 h10)
          have e11M : (11 : Fin 15) ∈ M := mem_of_pick 5 11 hpk11 (by decide)
          have ex4 : (4 : Fin 15) ∉ M := not_mem_of_cov 1 4 0 e0M (by decide) (by decide) (by decide)
          have ex14 : (14 : Fin 15) ∉ M := not_mem_of_cov 9 14 11 e11M (by decide) (by decide) (by decide)
          exact (notmem_all 8 (by intro c hc; rw [cE8] at hc; simp at hc; rcases hc with rfl|rfl|rfl <;> assumption)).elim
      · have hpk8 : pick 3 = 8 := force 3 8 {5,7,8} cE3 (by decide) (excl3 5 7 8 h5 h7)
        have e8M : (8 : Fin 15) ∈ M := mem_of_pick 3 8 hpk8 (by decide)
        have ex9 : (9 : Fin 15) ∉ M := not_mem_of_cov 4 9 6 e6M (by decide) (by decide) (by decide)
        by_cases h10 : (10 : Fin 15) ∈ M
        · have ex11 : (11 : Fin 15) ∉ M := not_mem_of_cov 5 11 10 h10 (by decide) (by decide) (by decide)
          have hpk10 : pick 5 = 10 := force 5 10 {9,11,10} (by rw [cE5]; decide) (by decide) (excl3 9 11 10 ex9 ex11)
          have e10M : (10 : Fin 15) ∈ M := mem_of_pick 5 10 hpk10 (by decide)
          have ex3 : (3 : Fin 15) ∉ M := not_mem_of_cov 1 3 0 e0M (by decide) (by decide) (by decide)
          have ex7 : (7 : Fin 15) ∉ M := not_mem_of_cov 3 7 8 e8M (by decide) (by decide) (by decide)
          have ex12 : (12 : Fin 15) ∉ M := not_mem_of_cov 7 12 10 e10M (by decide) (by decide) (by decide)
          exact (notmem_all 6 (by intro c hc; rw [cE6] at hc; simp at hc; rcases hc with rfl|rfl|rfl <;> assumption)).elim
        · have hpk11 : pick 5 = 11 := force 5 11 {9,10,11} cE5 (by decide) (excl3 9 10 11 ex9 h10)
          have e11M : (11 : Fin 15) ∈ M := mem_of_pick 5 11 hpk11 (by decide)
          have ex3 : (3 : Fin 15) ∉ M := not_mem_of_cov 1 3 0 e0M (by decide) (by decide) (by decide)
          have ex7 : (7 : Fin 15) ∉ M := not_mem_of_cov 3 7 8 e8M (by decide) (by decide) (by decide)
          have hpk12 : pick 6 = 12 := force 6 12 {3,7,12} cE6 (by decide) (excl3 3 7 12 ex3 ex7)
          have e12M : (12 : Fin 15) ∈ M := mem_of_pick 6 12 hpk12 (by decide)
          refine ⟨2, ?_⟩
          have hM : M = ({0,6,8,11,12} : Finset (Fin 15)) :=
            no_extra _ (by intro x hx; simp at hx; rcases hx with rfl|rfl|rfl|rfl|rfl <;> assumption) (by decide)
          rw [hM]; decide
  · have e1M : (1 : Fin 15) ∈ M := mem_of_pick 0 1 h0 (by decide)
    have ex0 : (0 : Fin 15) ∉ M := not_mem_of_cov 0 0 1 e1M (by decide) (by decide) (by decide)
    by_cases h3 : (3 : Fin 15) ∈ M
    · have ex4 : (4 : Fin 15) ∉ M := not_mem_of_cov 1 4 3 h3 (by decide) (by decide) (by decide)
      have hpk3 : pick 1 = 3 := force 1 3 {0,4,3} (by rw [cE1]; decide) (by decide) (excl3 0 4 3 ex0 ex4)
      have e3M : (3 : Fin 15) ∈ M := mem_of_pick 1 3 hpk3 (by decide)
      have ex5 : (5 : Fin 15) ∉ M := not_mem_of_cov 2 5 1 e1M (by decide) (by decide) (by decide)
      have ex7 : (7 : Fin 15) ∉ M := not_mem_of_cov 6 7 3 e3M (by decide) (by decide) (by decide)
      have hpk8 : pick 3 = 8 := force 3 8 {5,7,8} cE3 (by decide) (excl3 5 7 8 ex5 ex7)
      have e8M : (8 : Fin 15) ∈ M := mem_of_pick 3 8 hpk8 (by decide)
      have ex2 : (2 : Fin 15) ∉ M := not_mem_of_cov 0 2 1 e1M (by decide) (by decide) (by decide)
      have ex6 : (6 : Fin 15) ∉ M := not_mem_of_cov 2 6 1 e1M (by decide) (by decide) (by decide)
      have hpk9 : pick 4 = 9 := force 4 9 {2,6,9} cE4 (by decide) (excl3 2 6 9 ex2 ex6)
      have e9M : (9 : Fin 15) ∈ M := mem_of_pick 4 9 hpk9 (by decide)
      have ex10 : (10 : Fin 15) ∉ M := not_mem_of_cov 5 10 9 e9M (by decide) (by decide) (by decide)
      have ex12 : (12 : Fin 15) ∉ M := not_mem_of_cov 6 12 3 e3M (by decide) (by decide) (by decide)
      have hpk13 : pick 7 = 13 := force 7 13 {10,12,13} cE7 (by decide) (excl3 10 12 13 ex10 ex12)
      have e13M : (13 : Fin 15) ∈ M := mem_of_pick 7 13 hpk13 (by decide)
      refine ⟨3, ?_⟩
      have hM : M = ({1,3,8,9,13} : Finset (Fin 15)) :=
        no_extra _ (by intro x hx; simp at hx; rcases hx with rfl|rfl|rfl|rfl|rfl <;> assumption) (by decide)
      rw [hM]; decide
    · have hpk4 : pick 1 = 4 := force 1 4 {0,3,4} cE1 (by decide) (excl3 0 3 4 ex0 h3)
      have e4M : (4 : Fin 15) ∈ M := mem_of_pick 1 4 hpk4 (by decide)
      have ex5 : (5 : Fin 15) ∉ M := not_mem_of_cov 2 5 1 e1M (by decide) (by decide) (by decide)
      have ex8 : (8 : Fin 15) ∉ M := not_mem_of_cov 8 8 4 e4M (by decide) (by decide) (by decide)
      have hpk7 : pick 3 = 7 := force 3 7 {5,8,7} (by rw [cE3]; decide) (by decide) (excl3 5 8 7 ex5 ex8)
      have e7M : (7 : Fin 15) ∈ M := mem_of_pick 3 7 hpk7 (by decide)
      have ex2 : (2 : Fin 15) ∉ M := not_mem_of_cov 0 2 1 e1M (by decide) (by decide) (by decide)
      have ex6 : (6 : Fin 15) ∉ M := not_mem_of_cov 2 6 1 e1M (by decide) (by decide) (by decide)
      have hpk9 : pick 4 = 9 := force 4 9 {2,6,9} cE4 (by decide) (excl3 2 6 9 ex2 ex6)
      have e9M : (9 : Fin 15) ∈ M := mem_of_pick 4 9 hpk9 (by decide)
      have ex10 : (10 : Fin 15) ∉ M := not_mem_of_cov 5 10 9 e9M (by decide) (by decide) (by decide)
      have ex12 : (12 : Fin 15) ∉ M := not_mem_of_cov 6 12 7 e7M (by decide) (by decide) (by decide)
      have hpk13 : pick 7 = 13 := force 7 13 {10,12,13} cE7 (by decide) (excl3 10 12 13 ex10 ex12)
      have e13M : (13 : Fin 15) ∈ M := mem_of_pick 7 13 hpk13 (by decide)
      refine ⟨4, ?_⟩
      have hM : M = ({1,4,7,9,13} : Finset (Fin 15)) :=
        no_extra _ (by intro x hx; simp at hx; rcases hx with rfl|rfl|rfl|rfl|rfl <;> assumption) (by decide)
      rw [hM]; decide
  · have e2M : (2 : Fin 15) ∈ M := mem_of_pick 0 2 h0 (by decide)
    have ex0 : (0 : Fin 15) ∉ M := not_mem_of_cov 0 0 2 e2M (by decide) (by decide) (by decide)
    by_cases h3 : (3 : Fin 15) ∈ M
    · have ex4 : (4 : Fin 15) ∉ M := not_mem_of_cov 1 4 3 h3 (by decide) (by decide) (by decide)
      have hpk3 : pick 1 = 3 := force 1 3 {0,4,3} (by rw [cE1]; decide) (by decide) (excl3 0 4 3 ex0 ex4)
      have e3M : (3 : Fin 15) ∈ M := mem_of_pick 1 3 hpk3 (by decide)
      have ex1 : (1 : Fin 15) ∉ M := not_mem_of_cov 0 1 2 e2M (by decide) (by decide) (by decide)
      have ex6 : (6 : Fin 15) ∉ M := not_mem_of_cov 4 6 2 e2M (by decide) (by decide) (by decide)
      have hpk5 : pick 2 = 5 := force 2 5 {1,6,5} (by rw [cE2]; decide) (by decide) (excl3 1 6 5 ex1 ex6)
      have e5M : (5 : Fin 15) ∈ M := mem_of_pick 2 5 hpk5 (by decide)
      have ex9 : (9 : Fin 15) ∉ M := not_mem_of_cov 4 9 2 e2M (by decide) (by decide) (by decide)
      by_cases h10 : (10 : Fin 15) ∈ M
      · have ex11 : (11 : Fin 15) ∉ M := not_mem_of_cov 5 11 10 h10 (by decide) (by decide) (by decide)
        have hpk10 : pick 5 = 10 := force 5 10 {9,11,10} (by rw [cE5]; decide) (by decide) (excl3 9 11 10 ex9 ex11)
        have e10M : (10 : Fin 15) ∈ M := mem_of_pick 5 10 hpk10 (by decide)
        have ex8 : (8 : Fin 15) ∉ M := not_mem_of_cov 3 8 5 e5M (by decide) (by decide) (by decide)
        have hpk14 : pick 8 = 14 := force 8 14 {4,8,14} cE8 (by decide) (excl3 4 8 14 ex4 ex8)
        have e14M : (14 : Fin 15) ∈ M := mem_of_pick 8 14 hpk14 (by decide)
        refine ⟨5, ?_⟩
        have hM : M = ({2,3,5,10,14} : Finset (Fin 15)) :=
          no_extra _ (by intro x hx; simp at hx; rcases hx with rfl|rfl|rfl|rfl|rfl <;> assumption) (by decide)
        rw [hM]; decide
      · have hpk11 : pick 5 = 11 := force 5 11 {9,10,11} cE5 (by decide) (excl3 9 10 11 ex9 h10)
        have e11M : (11 : Fin 15) ∈ M := mem_of_pick 5 11 hpk11 (by decide)
        have ex8 : (8 : Fin 15) ∉ M := not_mem_of_cov 3 8 5 e5M (by decide) (by decide) (by decide)
        have ex14 : (14 : Fin 15) ∉ M := not_mem_of_cov 9 14 11 e11M (by decide) (by decide) (by decide)
        exact (notmem_all 8 (by intro c hc; rw [cE8] at hc; simp at hc; rcases hc with rfl|rfl|rfl <;> assumption)).elim
    · have hpk4 : pick 1 = 4 := force 1 4 {0,3,4} cE1 (by decide) (excl3 0 3 4 ex0 h3)
      have e4M : (4 : Fin 15) ∈ M := mem_of_pick 1 4 hpk4 (by decide)
      have ex1 : (1 : Fin 15) ∉ M := not_mem_of_cov 0 1 2 e2M (by decide) (by decide) (by decide)
      have ex6 : (6 : Fin 15) ∉ M := not_mem_of_cov 4 6 2 e2M (by decide) (by decide) (by decide)
      have hpk5 : pick 2 = 5 := force 2 5 {1,6,5} (by rw [cE2]; decide) (by decide) (excl3 1 6 5 ex1 ex6)
      have e5M : (5 : Fin 15) ∈ M := mem_of_pick 2 5 hpk5 (by decide)
      have ex9 : (9 : Fin 15) ∉ M := not_mem_of_cov 4 9 2 e2M (by decide) (by decide) (by decide)
      by_cases h10 : (10 : Fin 15) ∈ M
      · have ex11 : (11 : Fin 15) ∉ M := not_mem_of_cov 5 11 10 h10 (by decide) (by decide) (by decide)
        have hpk10 : pick 5 = 10 := force 5 10 {9,11,10} (by rw [cE5]; decide) (by decide) (excl3 9 11 10 ex9 ex11)
        have e10M : (10 : Fin 15) ∈ M := mem_of_pick 5 10 hpk10 (by decide)
        have ex3 : (3 : Fin 15) ∉ M := not_mem_of_cov 1 3 4 e4M (by decide) (by decide) (by decide)
        have ex7 : (7 : Fin 15) ∉ M := not_mem_of_cov 3 7 5 e5M (by decide) (by decide) (by decide)
        have ex12 : (12 : Fin 15) ∉ M := not_mem_of_cov 7 12 10 e10M (by decide) (by decide) (by decide)
        exact (notmem_all 6 (by intro c hc; rw [cE6] at hc; simp at hc; rcases hc with rfl|rfl|rfl <;> assumption)).elim
      · have hpk11 : pick 5 = 11 := force 5 11 {9,10,11} cE5 (by decide) (excl3 9 10 11 ex9 h10)
        have e11M : (11 : Fin 15) ∈ M := mem_of_pick 5 11 hpk11 (by decide)
        have ex3 : (3 : Fin 15) ∉ M := not_mem_of_cov 1 3 4 e4M (by decide) (by decide) (by decide)
        have ex7 : (7 : Fin 15) ∉ M := not_mem_of_cov 3 7 5 e5M (by decide) (by decide) (by decide)
        have hpk12 : pick 6 = 12 := force 6 12 {3,7,12} cE6 (by decide) (excl3 3 7 12 ex3 ex7)
        have e12M : (12 : Fin 15) ∈ M := mem_of_pick 6 12 hpk12 (by decide)
        refine ⟨6, ?_⟩
        have hM : M = ({2,4,5,11,12} : Finset (Fin 15)) :=
          no_extra _ (by intro x hx; simp at hx; rcases hx with rfl|rfl|rfl|rfl|rfl <;> assumption) (by decide)
        rw [hM]; decide
