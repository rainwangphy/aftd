import AFTD.Prelude
import AFTD.Kb.Tcs.SimpleGraphWeakOddness
import AFTD.Kb.Tcs.WeakOddnessLeCardAllThreeAddCardZero

/-!
# weak_oddness_le_card_of_third_colour_perfect

Topic: graphs   Node: 65209cf58536

Provenance: helper lemma. arXiv:2611.32276 (weak oddness to resistance ratios in snarks), proof of Theorem 1: the case p = q = 0 (every vertex incident with exactly one edge of the third colour, so the edges of the other colours form a 2-factor whose odd cycles each contain a deleted edge). Helper for weak_oddness_le_two_mul_resistance_sub_two.

Let G be a cubic graph on a finite vertex type, s a finite set of unordered pairs of vertices, and C a proper 3-edge-colouring (colours 0,1,2, i.e. a colouring of the line graph) of G with the edges of s deleted, such that every vertex is incident in G − s with exactly one edge of colour 2. Then the weak oddness of G is at most |s|.
-/

theorem weak_oddness_le_card_of_third_colour_perfect
    {V : Type*} [Fintype V] (G : SimpleGraph V)
    (hcub : ∀ v, Nat.card (G.neighborSet v) = 3)
    (s : Finset (Sym2 V))
    (C : (G.deleteEdges ↑s).lineGraph.Coloring (Fin 3))
    (h3 : ∀ v, ∃! w, ∃ h : (G.deleteEdges ↑s).Adj v w, C ⟨s(v, w), h⟩ = 2) :
    simple_graph_weak_oddness G ≤ s.card := by
  classical
  let H := G.deleteEdges ↑s
  let c : Sym2 V → Fin 4 := fun e =>
    if h : e ∈ H.edgeSet then (C ⟨e, h⟩).succ else 0
  have hc_in : ∀ v w (h : H.Adj v w), c s(v, w) = (C ⟨s(v, w), h⟩).succ := by
    intro v w h
    show (if h' : s(v, w) ∈ H.edgeSet then (C ⟨s(v, w), h'⟩).succ else 0) = _
    rw [dif_pos (H.mem_edgeSet.mpr h)]
  have hc_out : ∀ e, e ∉ H.edgeSet → c e = 0 := by
    intro e h
    simp only [c]
    rw [dif_neg h]
  have h3c : ∀ v w, G.Adj v w → (c s(v, w) = 3 ↔ ∃ h : H.Adj v w, C ⟨s(v, w), h⟩ = 2) := by
    intro v w hvw
    by_cases hH : H.Adj v w
    · rw [hc_in v w hH]
      constructor
      · intro h
        exact ⟨hH, Fin.succ_injective _ (by rw [h]; rfl)⟩
      · rintro ⟨h', h⟩
        rw [h]; rfl
    · rw [hc_out _ hH]
      constructor
      · intro h; exact absurd h (by decide)
      · rintro ⟨h', _⟩; exact absurd h' hH
  have hmain := weak_oddness_le_card_all_three_add_card_zero G c hcub ?_ ?_
  · refine hmain.trans ?_
    have hA : Nat.card {v // ∀ w, G.Adj v w → c s(v, w) = 3} = 0 := by
      rw [Nat.card_eq_zero]
      left
      refine ⟨fun ⟨v, hv⟩ => ?_⟩
      have h1 : 1 < Nat.card (G.neighborSet v) := by rw [hcub v]; omega
      rw [Nat.card_eq_fintype_card] at h1
      obtain ⟨⟨a, ha⟩, ⟨b, hb⟩, hab⟩ := Fintype.exists_pair_of_one_lt_card h1
      have hab' : a ≠ b := fun h => hab (Subtype.ext h)
      obtain ⟨w, _, hw⟩ := h3 v
      obtain ⟨ha', _⟩ := (h3c v a ha).mp (hv a ha)
      obtain ⟨hb', _⟩ := (h3c v b hb).mp (hv b hb)
      have e1 := hw a ((h3c v a ha).mp (hv a ha))
      have e2 := hw b ((h3c v b hb).mp (hv b hb))
      exact hab' (e1.trans e2.symm)
    rw [hA, zero_add]
    let ι : {e // e ∈ G.edgeSet ∧ c e = 0} → (↑s : Set (Sym2 V)) := fun e =>
      ⟨e.1, by
        by_contra hnot
        have hin : e.1 ∈ H.edgeSet := by
          rw [SimpleGraph.edgeSet_deleteEdges]; exact ⟨e.2.1, hnot⟩
        have := e.2.2
        simp only [c] at this
        rw [dif_pos hin] at this
        exact Fin.succ_ne_zero _ this⟩
    have hι : Function.Injective ι := by
      intro a b h
      apply Subtype.ext
      have := congrArg (fun x : (↑s : Set (Sym2 V)) => x.1) h
      exact this
    have := Nat.card_le_card_of_injective ι hι
    rw [Nat.card_coe_set_eq, Set.ncard_coe_finset] at this
    exact this
  · intro v
    have hiff : ∀ w, (G.Adj v w ∧ c s(v, w) = 3) ↔ ∃ h : H.Adj v w, C ⟨s(v, w), h⟩ = 2 := by
      intro w
      constructor
      · rintro ⟨hvw, h⟩; exact (h3c v w hvw).mp h
      · rintro ⟨h, h'⟩
        exact ⟨(SimpleGraph.deleteEdges_adj.mp h).1, (h3c v w (SimpleGraph.deleteEdges_adj.mp h).1).mpr ⟨h, h'⟩⟩
    have : Nat.card {w // G.Adj v w ∧ c s(v, w) = 3} = 1 := by
      rw [Nat.card_eq_one_iff_exists]
      obtain ⟨w, hw, hu⟩ := h3 v
      refine ⟨⟨w, (hiff w).mpr hw⟩, fun y => Subtype.ext (hu y.1 ((hiff y.1).mp y.2))⟩
    rw [this]; exact odd_one
  · intro v w₁ w₂ h₁ h₂ hne heq
    by_cases k₁ : H.Adj v w₁
    · by_cases k₂ : H.Adj v w₂
      · exfalso
        rw [hc_in v w₁ k₁, hc_in v w₂ k₂] at heq
        have heq' := Fin.succ_injective _ heq
        refine C.valid ?_ heq'
        rw [SimpleGraph.lineGraph_adj_iff_exists]
        refine ⟨?_, v, Sym2.mem_mk_left _ _, Sym2.mem_mk_left _ _⟩
        intro h
        have := congrArg Subtype.val h
        simp only [Sym2.eq_iff] at this
        rcases this with ⟨_, h⟩ | ⟨_, h⟩
        · exact hne h
        · subst h; exact H.irrefl k₁
      · exfalso
        rw [hc_in v w₁ k₁, hc_out _ k₂] at heq
        exact Fin.succ_ne_zero _ heq
    · left; exact hc_out _ k₁
