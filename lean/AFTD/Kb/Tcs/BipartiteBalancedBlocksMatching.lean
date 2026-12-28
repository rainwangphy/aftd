import AFTD.Prelude
import AFTD.Kb.Tcs.BipartiteRectangleBlockBudget

/-!
# bipartite_balanced_blocks_matching

Topic: graphs   Node: a1dd4960e9f6

Provenance: helper lemma. Helper toward OP-3897, arXiv:2612.27174 §4. Count split row pairs in the graph of diagonals. Inspired by the matching reduction for OP-3190, with integer charges for components in place of rational edge weights.

A finite graph of even order contains a family of complete bipartite blocks with equal-sized sides. Each vertex lies in at most d blocks, d positive. For every proper odd subset of vertices, at least d blocks have an edge across its boundary. Then the graph has a perfect matching.
-/

set_option maxHeartbeats 800000

open Finset in
theorem bipartite_balanced_blocks_matching {W P : Type}
    [Fintype W] [DecidableEq W] [Fintype P] (G : SimpleGraph W)
    (L R : P → Finset W) (d : ℕ) (dp : 0 < d) (even : Even (Fintype.card W))
    (equal : ∀ p, (L p).card = (R p).card)
    (adj : ∀ p, ∀ a ∈ L p, ∀ b ∈ R p, G.Adj a b)
    (deg : ∀ a, (univ.filter fun p => a ∈ L p ∪ R p).card ≤ d)
    (expand : ∀ C : Finset W, Odd C.card → C ≠ univ →
      d ≤ (univ.filter fun p => ∃ u ∈ L p, ∃ v ∈ R p,
        (u ∈ C ∧ v ∉ C) ∨ (v ∈ C ∧ u ∉ C)).card) :
    ∃ M : G.Subgraph, M.IsPerfectMatching := by
  classical
  rw [SimpleGraph.tutte]
  intro u hviol
  unfold SimpleGraph.IsTutteViolator at hviol
  set S := (⊤ : G.Subgraph).deleteVerts u with hS
  let cf : W → Option S.coe.ConnectedComponent := fun a =>
    if h : a ∈ S.verts then some (S.coe.connectedComponentMk ⟨a, h⟩) else none
  let Cc : S.coe.ConnectedComponent → Finset W := fun c => univ.filter (fun a => cf a = some c)
  have hmem : ∀ c a, a ∈ Cc c ↔ ∃ h : a ∈ S.verts, S.coe.connectedComponentMk ⟨a, h⟩ = c := by
    intro c a
    simp only [Cc, cf, mem_filter, mem_univ, true_and]
    by_cases h : a ∈ S.verts
    · simp [h]
    · simp [h]
  have hcard : ∀ c, (Cc c).card = c.supp.ncard := by
    intro c
    have : Cc c = (c.supp.toFinset).map ⟨Subtype.val, Subtype.val_injective⟩ := by
      ext a
      rw [hmem]
      simp only [mem_map, Set.mem_toFinset, SimpleGraph.ConnectedComponent.mem_supp_iff,
        Function.Embedding.coeFn_mk]
      constructor
      · rintro ⟨h, hc⟩; exact ⟨⟨a, h⟩, hc, rfl⟩
      · rintro ⟨⟨a', h⟩, hc, rfl⟩; exact ⟨h, hc⟩
    rw [this, card_map, Set.ncard_eq_toFinset_card']
  have hverts : ∀ a, a ∈ S.verts ↔ a ∉ u := by
    intro a; simp [hS]
  let U : Finset W := u.toFinset
  let O : Finset S.coe.ConnectedComponent := S.coe.oddComponents.toFinset
  let Q : P → S.coe.ConnectedComponent → Prop := fun p c =>
    ∃ x ∈ L p, ∃ y ∈ R p, (x ∈ Cc c ∧ y ∉ Cc c) ∨ (y ∈ Cc c ∧ x ∉ Cc c)
  have dense (c) (hc : c ∈ O) : d ≤ (univ.filter fun p => Q p c).card := by
    have odd : Odd (Cc c).card := by
      rw [hcard]
      simpa [O, SimpleGraph.oddComponents] using hc
    have prop : Cc c ≠ univ := by
      intro e
      rw [e,card_univ] at odd
      exact (Nat.not_even_iff_odd.mpr odd) even
    simpa only [Q] using expand (Cc c) odd prop
  have budget (p) : (O.filter (Q p)).card ≤ ((L p ∪ R p) ∩ U).card := by
    have links (x) (hx : x ∈ L p) (xu : x ∉ U) (y) (hy : y ∈ R p) (yu : y ∉ U) :
        cf x = cf y := by
      have xx : x ∉ u := by simpa [U] using xu
      have yy : y ∉ u := by simpa [U] using yu
      have vx := (hverts x).2 xx
      have vy := (hverts y).2 yy
      simp only [cf,dif_pos vx,dif_pos vy,Option.some.injEq]
      apply SimpleGraph.ConnectedComponent.sound
      apply SimpleGraph.Adj.reachable
      show S.coe.Adj ⟨x, vx⟩ ⟨y, vy⟩
      simp only [SimpleGraph.Subgraph.coe_adj, hS, SimpleGraph.Subgraph.deleteVerts_adj]
      refine ⟨by simp, xx, by simp, yy, ?_⟩
      simpa using adj p x hx y hy
    have mem (c x) : x ∈ Cc c ↔ x ∉ U ∧ cf x = some c := by
      constructor
      · intro hx
        have vx := ((hmem c x).mp hx).choose
        exact ⟨by simpa [U] using (hverts x).mp vx,(mem_filter.mp hx).2⟩
      · exact fun h => mem_filter.mpr ⟨mem_univ _,h.2⟩
    rw [← card_image_of_injective (O.filter (Q p)) (show Function.Injective
      (some : S.coe.ConnectedComponent → Option S.coe.ConnectedComponent) from by intro a b h; exact Option.some.inj h)]
    refine le_trans (card_le_card ?_) (bipartite_rectangle_block_budget (L p) (R p) U cf (equal p) links)
    intro b hb
    obtain ⟨c,hc,rfl⟩ := mem_image.mp hb
    obtain ⟨x,hx,y,hy,h⟩ := (mem_filter.mp hc).2
    exact mem_filter.mpr ⟨mem_univ _,x,hx,y,hy,by simpa only [mem] using h⟩
  have charges : ∑ p, ((L p ∪ R p) ∩ U).card ≤ U.card * d := by
    calc
      _ = ∑ p, ∑ a ∈ U, if a ∈ L p ∪ R p then 1 else (0 : ℕ) := by
        apply sum_congr rfl
        intro p _
        rw [← sum_filter]
        have e : U.filter (fun a => a ∈ L p ∪ R p) = (L p ∪ R p) ∩ U := by
          ext a
          simp [and_comm]
        rw [e]
        simp
      _ = ∑ a ∈ U, (univ.filter fun p => a ∈ L p ∪ R p).card := by
        rw [sum_comm]
        apply sum_congr rfl
        intro a _
        rw [← sum_filter]
        simp
      _ ≤ ∑ _a ∈ U, d := sum_le_sum fun a _ => deg a
      _ = U.card * d := by simp
  have bound : O.card * d ≤ U.card * d := by
    calc
      _ = ∑ _c ∈ O, d := by simp
      _ ≤ ∑ c ∈ O, (univ.filter fun p => Q p c).card := sum_le_sum dense
      _ = ∑ p, (O.filter (Q p)).card := by
        have cnt {α : Type} (Z : Finset α) (f : α → Prop) [DecidablePred f] :
            (Z.filter f).card = ∑ a ∈ Z, if f a then 1 else 0 := by
          rw [← sum_filter]
          simp
        simp only [cnt]
        rw [sum_comm]
      _ ≤ _ := (sum_le_sum fun p _ => budget p).trans charges
  have h5 := Nat.le_of_mul_le_mul_right bound dp
  have e1 : u.ncard = U.card := by simp [U, Set.ncard_eq_toFinset_card']
  have e2 : S.coe.oddComponents.ncard = O.card := by simp [O, Set.ncard_eq_toFinset_card']
  omega
