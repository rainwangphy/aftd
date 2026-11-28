import AFTD.Prelude
import AFTD.Kb.Tcs.In1261SevenGraph
import AFTD.Kb.Tcs.In1261SevenForbiddenOrdered

/-!
# in1277_seven_control_large_balanced_cross_match

Topic: graphs   Node: cc5b0122bbdf

Provenance: helper lemma. OP-1957 seven-block control; experiment 43907; arXiv:2611.22690.

Equally large sets of at least five vertices from the two fourteen-vertex halves of the explicit seven-block control induce a graph with a perfect matching.
-/

private noncomputable instance in1277_seven_control_large_balanced_cross_match_dec :
    DecidableRel in1261_seven_graph.Adj := fun _ _ => Classical.propDecidable _

private lemma in1277_seven_control_large_balanced_cross_match_adj_iff (u v : Fin 28)
    (hu : u.val < 14) (hv : 14 ≤ v.val) :
    in1261_seven_graph.Adj u v ↔
      ¬ ((u.val = 0 ∧ v.val = 21) ∨
          (1 ≤ u.val ∧ u.val ≤ 3 ∧ (v.val = 14 ∨ v.val = 21))) := by
  have hmin : min u.val v.val = u.val := Nat.min_eq_left (by omega)
  have hmax : max u.val v.val = v.val := Nat.max_eq_right (by omega)
  have huv : u ≠ v := by intro h; rw [h] at hu; omega
  unfold in1261_seven_graph
  simp only [hmin, hmax]
  have hforb : in1261_seven_forbidden_ordered u.val v.val ↔
      (u.val = 0 ∧ v.val = 21) ∨
        (1 ≤ u.val ∧ u.val ≤ 3 ∧ (v.val = 14 ∨ v.val = 21)) := by
    unfold in1261_seven_forbidden_ordered; omega
  rw [hforb]
  exact ⟨fun h => h.2, fun h => ⟨huv, h⟩⟩

private lemma in1277_seven_control_large_balanced_cross_match_adj_ge_four
    (u v : Fin 28) (hu4 : 4 ≤ u.val) (hu : u.val < 14) (hv : 14 ≤ v.val) :
    in1261_seven_graph.Adj u v := by
  rw [in1277_seven_control_large_balanced_cross_match_adj_iff u v hu hv]
  intro h
  rcases h with ⟨h0, -⟩ | ⟨h1, h3, -⟩ <;> omega

private lemma in1277_seven_control_large_balanced_cross_match_adj_zero
    (v : Fin 28) (hv : 14 ≤ v.val) :
    in1261_seven_graph.Adj (0 : Fin 28) v ↔ v.val ≠ 21 := by
  rw [in1277_seven_control_large_balanced_cross_match_adj_iff (0 : Fin 28) v (by decide) hv]
  constructor
  · intro h; by_contra hc; exact h (Or.inl ⟨rfl, hc⟩)
  · intro h; rintro (⟨-, h21⟩ | ⟨h1, -⟩)
    · exact h h21
    · omega

private lemma in1277_seven_control_large_balanced_cross_match_adj_low
    (u v : Fin 28) (hu1 : 1 ≤ u.val) (hu3 : u.val ≤ 3) (hv : 14 ≤ v.val) :
    in1261_seven_graph.Adj u v ↔ v.val ≠ 14 ∧ v.val ≠ 21 := by
  rw [in1277_seven_control_large_balanced_cross_match_adj_iff u v (by omega) hv]
  constructor
  · intro h
    exact ⟨fun h14 => h (Or.inr ⟨hu1, hu3, Or.inl h14⟩),
           fun h21 => h (Or.inr ⟨hu1, hu3, Or.inr h21⟩)⟩
  · rintro ⟨h14, h21⟩ (⟨h0, -⟩ | ⟨-, -, h14' | h21'⟩)
    · omega
    · exact h14 h14'
    · exact h21 h21'

private lemma in1277_seven_control_large_balanced_cross_match_card_le_four
    (X : Finset (Fin 28)) (s : Finset ↥X) (h : ∀ x ∈ s, x.val.val < 4) : s.card ≤ 4 := by
  have himg : s.image (fun x : ↥X => x.val) ⊆ ({0,1,2,3} : Finset (Fin 28)) := by
    intro v hv
    rw [Finset.mem_image] at hv
    obtain ⟨x, hxs, rfl⟩ := hv
    have hx := h x hxs
    have h4 : x.val.val = 0 ∨ x.val.val = 1 ∨ x.val.val = 2 ∨ x.val.val = 3 := by omega
    rcases h4 with h0 | h1 | h2 | h3
    · have : x.val = 0 := Fin.ext (by simpa using h0); simp [this]
    · have : x.val = 1 := Fin.ext (by simpa using h1); simp [this]
    · have : x.val = 2 := Fin.ext (by simpa using h2); simp [this]
    · have : x.val = 3 := Fin.ext (by simpa using h3); simp [this]
  calc s.card = (s.image (fun x : ↥X => x.val)).card :=
        (Finset.card_image_of_injective s Subtype.val_injective).symm
    _ ≤ ({0,1,2,3} : Finset (Fin 28)).card := Finset.card_le_card himg
    _ = 4 := by decide

private lemma in1277_seven_control_large_balanced_cross_match_card_le_three
    (X : Finset (Fin 28)) (s : Finset ↥X)
    (h : ∀ x ∈ s, x.val.val ≤ 3 ∧ x.val.val ≠ 0) : s.card ≤ 3 := by
  have himg : s.image (fun x : ↥X => x.val) ⊆ ({1,2,3} : Finset (Fin 28)) := by
    intro v hv
    rw [Finset.mem_image] at hv
    obtain ⟨x, hxs, rfl⟩ := hv
    obtain ⟨hle, hne⟩ := h x hxs
    have h4 : x.val.val = 1 ∨ x.val.val = 2 ∨ x.val.val = 3 := by omega
    rcases h4 with h0 | h1 | h2
    · have : x.val = 1 := Fin.ext (by simpa using h0); simp [this]
    · have : x.val = 2 := Fin.ext (by simpa using h1); simp [this]
    · have : x.val = 3 := Fin.ext (by simpa using h2); simp [this]
  calc s.card = (s.image (fun x : ↥X => x.val)).card :=
        (Finset.card_image_of_injective s Subtype.val_injective).symm
    _ ≤ ({1,2,3} : Finset (Fin 28)).card := Finset.card_le_card himg
    _ = 3 := by decide

private lemma in1277_seven_control_large_balanced_cross_match_hall
    (X Y : Finset (Fin 28)) (hX : X ⊆ {0,1,2,3,4,5,6,7,8,9,10,11,12,13})
    (hY : Y ⊆ {14,15,16,17,18,19,20,21,22,23,24,25,26,27})
    (hsize : 5 ≤ X.card) (hcard : X.card = Y.card) :
    ∀ s : Finset ↥X,
      s.card ≤ (s.biUnion (fun x => Y.filter (fun y => in1261_seven_graph.Adj x.val y))).card := by
  classical
  intro s
  have hx_lt : ∀ x : Fin 28, x ∈ X → x.val < 14 := by
    intro x hx
    have h := hX hx
    simp only [Finset.mem_insert, Finset.mem_singleton] at h
    omega
  have hy_ge : ∀ y : Fin 28, y ∈ Y → 14 ≤ y.val := by
    intro y hy
    have h := hY hy
    simp only [Finset.mem_insert, Finset.mem_singleton] at h
    omega
  by_cases hA : ∃ x ∈ s, 4 ≤ x.val.val
  · obtain ⟨x, hxs, hx4⟩ := hA
    have hsub : Y ⊆ s.biUnion (fun x => Y.filter (fun y => in1261_seven_graph.Adj x.val y)) := by
      intro y hy
      rw [Finset.mem_biUnion]
      refine ⟨x, hxs, ?_⟩
      rw [Finset.mem_filter]
      exact ⟨hy, in1277_seven_control_large_balanced_cross_match_adj_ge_four
        x.val y hx4 (hx_lt x.val x.property) (hy_ge y hy)⟩
    calc s.card ≤ X.card := by simpa using Finset.card_le_univ s
      _ = Y.card := hcard
      _ ≤ _ := Finset.card_le_card hsub
  · by_cases h0 : ∃ x ∈ s, x.val.val = 0
    · obtain ⟨x, hxs, hx0⟩ := h0
      have hx : x.val = 0 := Fin.ext (by simpa using hx0)
      have hsub : Y.erase (21 : Fin 28) ⊆
          s.biUnion (fun x => Y.filter (fun y => in1261_seven_graph.Adj x.val y)) := by
        intro y hy
        rw [Finset.mem_erase] at hy
        obtain ⟨hyne, hyY⟩ := hy
        rw [Finset.mem_biUnion]
        refine ⟨x, hxs, ?_⟩
        rw [Finset.mem_filter]
        refine ⟨hyY, ?_⟩
        rw [hx, in1277_seven_control_large_balanced_cross_match_adj_zero y (hy_ge y hyY)]
        intro hval
        exact hyne (Fin.ext (by simpa using hval))
      have hscard4 : s.card ≤ 4 := by
        apply in1277_seven_control_large_balanced_cross_match_card_le_four
        intro x hx
        by_contra hc
        exact hA ⟨x, hx, by omega⟩
      calc s.card ≤ X.card - 1 := by omega
        _ = Y.card - 1 := by rw [hcard]
        _ ≤ (Y.erase (21 : Fin 28)).card := Finset.pred_card_le_card_erase
        _ ≤ _ := Finset.card_le_card hsub
    · by_cases hs : s = ∅
      · simp [hs]
      · obtain ⟨x, hxs⟩ := Finset.nonempty_iff_ne_empty.mpr hs
        have hxne : x.val.val ≠ 0 := fun he => h0 ⟨x, hxs, he⟩
        have hxlt : x.val.val ≤ 3 := by
          by_contra hc
          exact hA ⟨x, hxs, by omega⟩
        have hsub : (Y.erase (14 : Fin 28)).erase (21 : Fin 28) ⊆
            s.biUnion (fun x => Y.filter (fun y => in1261_seven_graph.Adj x.val y)) := by
          intro y hy
          rw [Finset.mem_erase, Finset.mem_erase] at hy
          obtain ⟨hy21, hy14, hyY⟩ := hy
          rw [Finset.mem_biUnion]
          refine ⟨x, hxs, ?_⟩
          rw [Finset.mem_filter]
          refine ⟨hyY, ?_⟩
          rw [in1277_seven_control_large_balanced_cross_match_adj_low x.val y (by omega) hxlt
            (hy_ge y hyY)]
          exact ⟨fun h14 => hy14 (Fin.ext (by simpa using h14)),
                 fun h21 => hy21 (Fin.ext (by simpa using h21))⟩
        have hscard3 : s.card ≤ 3 := by
          apply in1277_seven_control_large_balanced_cross_match_card_le_three
          intro x hx
          exact ⟨by by_contra hc; exact hA ⟨x, hx, by omega⟩,
                 fun he => h0 ⟨x, hx, he⟩⟩
        calc s.card ≤ 3 := hscard3
          _ ≤ X.card - 2 := by omega
          _ = Y.card - 2 := by rw [hcard]
          _ ≤ ((Y.erase (14 : Fin 28)).erase (21 : Fin 28)).card := by
                have h1 := Finset.pred_card_le_card_erase (s := Y) (a := (14 : Fin 28))
                have h2 := Finset.pred_card_le_card_erase (s := Y.erase (14 : Fin 28))
                  (a := (21 : Fin 28))
                omega
          _ ≤ _ := Finset.card_le_card hsub

private lemma in1277_seven_control_large_balanced_cross_match_xlt
    (X : Finset (Fin 28)) (hX : X ⊆ {0,1,2,3,4,5,6,7,8,9,10,11,12,13}) :
    ∀ x : Fin 28, x ∈ X → x.val < 14 := by
  intro x hx
  have h := hX hx
  simp only [Finset.mem_insert, Finset.mem_singleton] at h
  omega

private lemma in1277_seven_control_large_balanced_cross_match_yge
    (Y : Finset (Fin 28)) (hY : Y ⊆ {14,15,16,17,18,19,20,21,22,23,24,25,26,27}) :
    ∀ y : Fin 28, y ∈ Y → 14 ≤ y.val := by
  intro y hy
  have h := hY hy
  simp only [Finset.mem_insert, Finset.mem_singleton] at h
  omega

theorem in1277_seven_control_large_balanced_cross_match (X Y : Finset (Fin 28)) (hX : X ⊆ {0,1,2,3,4,5,6,7,8,9,10,11,12,13}) (hY : Y ⊆ {14,15,16,17,18,19,20,21,22,23,24,25,26,27}) (hsize : 5 ≤ X.card) (hcard : X.card = Y.card) : ∃ M : (in1261_seven_graph.induce {v | v ∈ X ∪ Y}).Subgraph, M.IsPerfectMatching := by
  classical
  obtain ⟨f, hf_inj, hf_mem⟩ :=
    Finset.all_card_le_biUnion_card_iff_exists_injective
      (fun x : ↥X => Y.filter (fun y => in1261_seven_graph.Adj x.val y)) |>.mp
      (in1277_seven_control_large_balanced_cross_match_hall X Y hX hY hsize hcard)
  have hfY : ∀ x : ↥X, f x ∈ Y := fun x => (Finset.mem_filter.mp (hf_mem x)).1
  let fy : ↥X → ↥Y := fun x => ⟨f x, hfY x⟩
  have hfy_inj : Function.Injective fy := by
    intro a b hab
    apply hf_inj
    exact Subtype.ext_iff.mp hab
  have hfy_bij : Function.Bijective fy := by
    rw [Fintype.bijective_iff_injective_and_card]
    exact ⟨hfy_inj, by simp [Fintype.card_coe, hcard]⟩
  let eXY : ↥X ≃ ↥Y := Equiv.ofBijective fy hfy_bij
  have heapply : ∀ x : ↥X, (eXY x).val = f x := fun x => rfl
  have hadj : ∀ a : ↥(↑X : Set (Fin 28)), in1261_seven_graph.Adj a (eXY a) := by
    intro a
    have h := (Finset.mem_filter.mp (hf_mem ⟨a.val, a.property⟩)).2
    simpa [heapply] using h
  have hdisj : Disjoint (↑X : Set (Fin 28)) ↑Y := by
    rw [Set.disjoint_left]
    intro v hvx hvy
    have h1 := in1277_seven_control_large_balanced_cross_match_xlt X hX v hvx
    have h2 := in1277_seven_control_large_balanced_cross_match_yge Y hY v hvy
    omega
  obtain ⟨M, hMverts, hMmatch⟩ :=
    SimpleGraph.Subgraph.IsMatching.exists_of_disjoint_sets_of_equiv
      (G := in1261_seven_graph) hdisj eXY hadj
  have hunion : (↑X : Set (Fin 28)) ∪ ↑Y = {v : Fin 28 | v ∈ X ∪ Y} := by
    ext v
    simp [Finset.mem_union]
  refine ⟨{
    verts := Set.univ
    Adj := fun a b => M.Adj a.val b.val
    adj_sub := ?_
    edge_vert := ?_
    symm := ⟨fun a b h => M.adj_symm h⟩ }, ?_, ?_⟩
  · intro a b h
    exact SimpleGraph.induce_adj.mpr (M.adj_sub h)
  · intro a b h
    exact Set.mem_univ a
  · intro a ha
    have haM : a.val ∈ M.verts := by
      rw [hMverts, hunion]
      exact a.property
    obtain ⟨w, hw1, hw2⟩ := hMmatch haM
    have hwmem : w ∈ X ∪ Y := by
      have hw' : w ∈ (↑X : Set (Fin 28)) ∪ ↑Y := by
        have h := M.edge_vert hw1.symm
        rwa [hMverts] at h
      rw [hunion] at hw'
      simpa using hw'
    refine ⟨⟨w, hwmem⟩, hw1, ?_⟩
    intro y hy
    exact Subtype.ext (hw2 y.val hy)
  · intro v
    exact Set.mem_univ v
