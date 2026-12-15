import AFTD.Prelude
import AFTD.Kb.Physics.TreeGraphStateExtremalGraph
import AFTD.Kb.GameTheoryEconomics.ArenaReachableTrans

/-!
# tree_graph_state_extremal_graph_is_tree

Topic: quantum_mechanics   Node: d37ccf254353

Provenance: helper lemma. arXiv:2612.15830; OP-3622

For every natural number n ≥ 2, the extremal graph D_n is a tree.
-/

lemma tree_graph_state_extremal_graph_is_tree_adj_iff_even {n : ℕ} (he : Even n) (u v : Fin n) :
    (tree_graph_state_extremal_graph n).Adj u v ↔
      u.val + 1 = v.val ∨ v.val + 1 = u.val := by
  dsimp [tree_graph_state_extremal_graph, SimpleGraph.fromRel]
  simp only [if_pos he]
  constructor
  · rintro ⟨-, h⟩; exact h
  · intro h; refine ⟨?_, h⟩
    rintro rfl
    rcases h with h | h <;> omega

lemma tree_graph_state_extremal_graph_is_tree_adj_iff_odd {n : ℕ} (hn : 2 ≤ n) (ho : ¬ Even n) (u v : Fin n) :
    (tree_graph_state_extremal_graph n).Adj u v ↔
      ((u.val + 1 = v.val ∧ v.val < n - 1) ∨ (u.val = 1 ∧ v.val = n - 1)) ∨
      ((v.val + 1 = u.val ∧ u.val < n - 1) ∨ (v.val = 1 ∧ u.val = n - 1)) := by
  dsimp [tree_graph_state_extremal_graph, SimpleGraph.fromRel]
  simp only [if_neg ho]
  constructor
  · rintro ⟨-, h⟩; exact h
  · intro h; refine ⟨?_, h⟩
    have h3 : 3 ≤ n := by
      obtain ⟨k, hk⟩ : ∃ k, n = 2 * k + 1 := Nat.not_even_iff_odd.mp ho
      omega
    rintro rfl
    rcases h with ((h | h) | (h | h)) <;> omega

lemma tree_graph_state_extremal_graph_is_tree_reachable_zero_even {n : ℕ} (hn : 2 ≤ n) (he : Even n) :
    ∀ u : Fin n, (tree_graph_state_extremal_graph n).Reachable ⟨0, by omega⟩ u := by
  let G := tree_graph_state_extremal_graph n
  intro u
  rcases u with ⟨k, hk⟩
  induction k with
  | zero => exact SimpleGraph.Reachable.refl _
  | succ m ih =>
    have hm : m < n := by omega
    have hreach_m : G.Reachable ⟨0, by omega⟩ ⟨m, hm⟩ := ih hm
    have hadj : G.Adj ⟨m, hm⟩ ⟨m + 1, hk⟩ := by
      rw [tree_graph_state_extremal_graph_is_tree_adj_iff_even he]
      left; rfl
    exact hreach_m.trans hadj.reachable

lemma tree_graph_state_extremal_graph_is_tree_reachable_zero_odd {n : ℕ} (hn : 2 ≤ n) (ho : ¬ Even n) :
    ∀ u : Fin n, (tree_graph_state_extremal_graph n).Reachable ⟨0, by omega⟩ u := by
  let G := tree_graph_state_extremal_graph n
  have h3 : 3 ≤ n := by
    obtain ⟨k, hk⟩ : ∃ k, n = 2 * k + 1 := Nat.not_even_iff_odd.mp ho
    omega
  have hpath : ∀ (k : ℕ) (hk : k < n - 1), G.Reachable ⟨0, by omega⟩ ⟨k, by omega⟩ := by
    intro k
    induction k with
    | zero => intro _; exact SimpleGraph.Reachable.refl _
    | succ m ih =>
      intro hm1
      have hm : m < n - 1 := by omega
      have hreach_m := ih hm
      have hadj : G.Adj ⟨m, by omega⟩ ⟨m + 1, by omega⟩ := by
        rw [tree_graph_state_extremal_graph_is_tree_adj_iff_odd hn ho]
        left; left; exact ⟨rfl, hm1⟩
      exact hreach_m.trans hadj.reachable
  intro ⟨k, hk⟩
  by_cases hk1 : k < n - 1
  · exact hpath k hk1
  · have hkeq : k = n - 1 := by omega
    subst hkeq
    have hreach1 : G.Reachable ⟨0, by omega⟩ ⟨1, by omega⟩ := hpath 1 (by omega)
    have hadj1 : G.Adj ⟨1, by omega⟩ ⟨n - 1, hk⟩ := by
      rw [tree_graph_state_extremal_graph_is_tree_adj_iff_odd hn ho]
      left; right; exact ⟨rfl, rfl⟩
    exact hreach1.trans hadj1.reachable

lemma tree_graph_state_extremal_graph_is_tree_card_edgeSet_even {n : ℕ} (hn : 2 ≤ n) (he : Even n) :
    Nat.card ↑(tree_graph_state_extremal_graph n).edgeSet = n - 1 := by
  let G := tree_graph_state_extremal_graph n
  let f : Fin (n - 1) → G.edgeSet := fun ⟨i, hi⟩ =>
    ⟨s(⟨i, by omega⟩, ⟨i + 1, by omega⟩), by
      rw [SimpleGraph.mem_edgeSet, tree_graph_state_extremal_graph_is_tree_adj_iff_even he]
      left; rfl⟩
  have hinj : Function.Injective f := by
    intro ⟨i, hi⟩ ⟨j, hj⟩ hij
    dsimp [f] at hij
    rw [Subtype.mk.injEq, Sym2.eq_iff] at hij
    ext
    rcases hij with ⟨h1, h2⟩ | ⟨h1, h2⟩
    · rw [Fin.ext_iff] at h1; exact h1
    · rw [Fin.ext_iff] at h1 h2
      dsimp at h1 h2
      omega
  have hsurj : Function.Surjective f := by
    rintro ⟨e, he_edge⟩
    induction e using Sym2.inductionOn with
    | hf u v =>
      rw [SimpleGraph.mem_edgeSet, tree_graph_state_extremal_graph_is_tree_adj_iff_even he] at he_edge
      rcases he_edge with h | h
      · have hi : u.val < n - 1 := by
          have := v.isLt
          omega
        use ⟨u.val, hi⟩
        apply Subtype.ext
        dsimp [f]
        rw [Sym2.eq_iff]
        left
        refine ⟨by ext; rfl, by ext; exact h⟩
      · have hi : v.val < n - 1 := by
          have := u.isLt
          omega
        use ⟨v.val, hi⟩
        apply Subtype.ext
        dsimp [f]
        rw [Sym2.eq_iff]
        right
        refine ⟨by ext; rfl, by ext; exact h⟩
  have e : Fin (n - 1) ≃ G.edgeSet := Equiv.ofBijective f ⟨hinj, hsurj⟩
  rw [← Nat.card_congr e, Nat.card_fin]

lemma tree_graph_state_extremal_graph_is_tree_card_edgeSet_odd {n : ℕ} (hn : 2 ≤ n) (ho : ¬ Even n) :
    Nat.card ↑(tree_graph_state_extremal_graph n).edgeSet = n - 1 := by
  let G := tree_graph_state_extremal_graph n
  have h3 : 3 ≤ n := by
    obtain ⟨k, hk⟩ : ∃ k, n = 2 * k + 1 := Nat.not_even_iff_odd.mp ho
    omega
  let f : Fin (n - 1) → G.edgeSet := fun ⟨i, hi⟩ =>
    if h : i < n - 2 then
      ⟨s(⟨i, by omega⟩, ⟨i + 1, by omega⟩), by
        rw [SimpleGraph.mem_edgeSet, tree_graph_state_extremal_graph_is_tree_adj_iff_odd hn ho]
        left; left
        refine ⟨rfl, ?_⟩
        dsimp
        omega⟩
    else
      ⟨s(⟨1, by omega⟩, ⟨n - 1, by omega⟩), by
        rw [SimpleGraph.mem_edgeSet, tree_graph_state_extremal_graph_is_tree_adj_iff_odd hn ho]
        left; right; exact ⟨rfl, rfl⟩⟩
  have hinj : Function.Injective f := by
    intro ⟨i, hi⟩ ⟨j, hj⟩ hij
    dsimp [f] at hij
    split_ifs at hij with hi1 hj1 hj1
    · rw [Subtype.mk.injEq, Sym2.eq_iff] at hij
      ext
      rcases hij with ⟨h1, h2⟩ | ⟨h1, h2⟩
      · rw [Fin.ext_iff] at h1; exact h1
      · rw [Fin.ext_iff] at h1 h2; dsimp at h1 h2; omega
    · rw [Subtype.mk.injEq, Sym2.eq_iff] at hij
      exfalso
      have hj_eq : j = n - 2 := by omega
      rcases hij with ⟨h1, h2⟩ | ⟨h1, h2⟩
      · rw [Fin.ext_iff] at h1 h2; dsimp at h1 h2; omega
      · rw [Fin.ext_iff] at h1 h2; dsimp at h1 h2; omega
    · rw [Subtype.mk.injEq, Sym2.eq_iff] at hij
      exfalso
      have hi_eq : i = n - 2 := by omega
      rcases hij with ⟨h1, h2⟩ | ⟨h1, h2⟩
      · rw [Fin.ext_iff] at h1 h2; dsimp at h1 h2; omega
      · rw [Fin.ext_iff] at h1 h2; dsimp at h1 h2; omega
    · ext; dsimp; omega
  have hsurj : Function.Surjective f := by
    rintro ⟨e, he_edge⟩
    induction e using Sym2.inductionOn with
    | hf u v =>
      rw [SimpleGraph.mem_edgeSet, tree_graph_state_extremal_graph_is_tree_adj_iff_odd hn ho] at he_edge
      rcases he_edge with ((h | h) | (h | h))
      · have hi : u.val < n - 1 := by omega
        use ⟨u.val, hi⟩
        apply Subtype.ext
        dsimp [f]
        rw [dif_pos (by omega)]
        rw [Sym2.eq_iff]
        left
        refine ⟨by ext; rfl, by ext; exact h.1⟩
      · have hi : n - 2 < n - 1 := by omega
        use ⟨n - 2, hi⟩
        apply Subtype.ext
        dsimp [f]
        rw [dif_neg (by omega)]
        rw [Sym2.eq_iff]
        left
        refine ⟨by ext; exact h.1.symm, by ext; exact h.2.symm⟩
      · have hi : v.val < n - 1 := by omega
        use ⟨v.val, hi⟩
        apply Subtype.ext
        dsimp [f]
        rw [dif_pos (by omega)]
        rw [Sym2.eq_iff]
        right
        refine ⟨by ext; rfl, by ext; exact h.1⟩
      · have hi : n - 2 < n - 1 := by omega
        use ⟨n - 2, hi⟩
        apply Subtype.ext
        dsimp [f]
        rw [dif_neg (by omega)]
        rw [Sym2.eq_iff]
        right
        refine ⟨by ext; exact h.1.symm, by ext; exact h.2.symm⟩
  have e : Fin (n - 1) ≃ G.edgeSet := Equiv.ofBijective f ⟨hinj, hsurj⟩
  rw [← Nat.card_congr e, Nat.card_fin]

/-- The extremal graph D_n is a tree for every n ≥ 2. -/
theorem tree_graph_state_extremal_graph_is_tree (n : ℕ) (hn : 2 ≤ n) :
    (tree_graph_state_extremal_graph n).IsTree := by
  let G := tree_graph_state_extremal_graph n
  rw [SimpleGraph.isTree_iff_connected_and_card]
  have hcard_fin : Nat.card (Fin n) = n := Nat.card_fin n
  have _h_nonempty : Nonempty (Fin n) := ⟨⟨0, by omega⟩⟩
  by_cases he : Even n
  · have hreach := tree_graph_state_extremal_graph_is_tree_reachable_zero_even hn he
    have hconn : G.Connected := ⟨fun u v => (hreach u).symm.trans (hreach v)⟩
    have hcard : Nat.card ↑G.edgeSet = n - 1 := tree_graph_state_extremal_graph_is_tree_card_edgeSet_even hn he
    refine ⟨hconn, ?_⟩
    rw [hcard, hcard_fin]
    omega
  · have hreach := tree_graph_state_extremal_graph_is_tree_reachable_zero_odd hn he
    have hconn : G.Connected := ⟨fun u v => (hreach u).symm.trans (hreach v)⟩
    have hcard : Nat.card ↑G.edgeSet = n - 1 := tree_graph_state_extremal_graph_is_tree_card_edgeSet_odd hn he
    refine ⟨hconn, ?_⟩
    rw [hcard, hcard_fin]
    omega
