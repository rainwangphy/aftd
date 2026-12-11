import AFTD.Prelude

/-!
# winkler_two_eq_bound

Topic: combinatorics   Node: e373b26821c1

Provenance: formalization of a published result. Source: arXiv:2612.11309 Sec. 5, lines 567, 610-612

In Winkler's puzzle of sorting pairs of cards across 2 bins arranged in a line, where bin i initially contains two cards labeled with its reverse destination 1 - i and adjacent bins can exchange single cards, the shortest path distance in the transition graph to reach the goal configuration where each bin i contains two cards labeled i is 2.
-/

def winkler_two_eq_bound_rel (c1 c2 : Fin 2 → Sym2 (Fin 2)) : Prop :=
  ∃ (i : ℕ) (hi : i + 1 < 2) (x y z w : Fin 2),
    x ≠ y ∧
    c1 ⟨i, Nat.lt_of_succ_lt hi⟩ = s(x, z) ∧
    c1 ⟨i + 1, hi⟩ = s(y, w) ∧
    c2 ⟨i, Nat.lt_of_succ_lt hi⟩ = s(y, z) ∧
    c2 ⟨i + 1, hi⟩ = s(x, w) ∧
    ∀ (j : Fin 2), j.val ≠ i → j.val ≠ i + 1 → c2 j = c1 j

def winkler_two_eq_bound_G : SimpleGraph (Fin 2 → Sym2 (Fin 2)) :=
  SimpleGraph.fromRel winkler_two_eq_bound_rel

def winkler_two_eq_bound_start : Fin 2 → Sym2 (Fin 2) := fun i => s(Fin.rev i, Fin.rev i)
def winkler_two_eq_bound_goal : Fin 2 → Sym2 (Fin 2) := fun i => s(i, i)
def winkler_two_eq_bound_mid : Fin 2 → Sym2 (Fin 2) := fun _ => s((0 : Fin 2), (1 : Fin 2))

lemma winkler_two_eq_bound_rel_start_mid :
    winkler_two_eq_bound_rel winkler_two_eq_bound_start winkler_two_eq_bound_mid := by
  use 0, (by decide), 1, 0, 1, 0
  refine ⟨by decide, rfl, rfl, rfl, Sym2.eq_swap, fun j hj1 hj2 => by omega⟩

lemma winkler_two_eq_bound_rel_mid_goal :
    winkler_two_eq_bound_rel winkler_two_eq_bound_mid winkler_two_eq_bound_goal := by
  use 0, (by decide), 1, 0, 0, 1
  refine ⟨by decide, Sym2.eq_swap, rfl, rfl, rfl, fun j hj1 hj2 => by omega⟩

lemma winkler_two_eq_bound_start_ne_mid :
    winkler_two_eq_bound_start ≠ winkler_two_eq_bound_mid := by
  intro h
  have h0 := congr_fun h 0
  revert h0
  decide

lemma winkler_two_eq_bound_mid_ne_goal :
    winkler_two_eq_bound_mid ≠ winkler_two_eq_bound_goal := by
  intro h
  have h0 := congr_fun h 0
  revert h0
  decide

lemma winkler_two_eq_bound_adj_start_mid :
    winkler_two_eq_bound_G.Adj winkler_two_eq_bound_start winkler_two_eq_bound_mid := by
  rw [winkler_two_eq_bound_G, SimpleGraph.fromRel_adj]
  exact ⟨winkler_two_eq_bound_start_ne_mid, Or.inl winkler_two_eq_bound_rel_start_mid⟩

lemma winkler_two_eq_bound_adj_mid_goal :
    winkler_two_eq_bound_G.Adj winkler_two_eq_bound_mid winkler_two_eq_bound_goal := by
  rw [winkler_two_eq_bound_G, SimpleGraph.fromRel_adj]
  exact ⟨winkler_two_eq_bound_mid_ne_goal, Or.inl winkler_two_eq_bound_rel_mid_goal⟩

lemma winkler_two_eq_bound_not_rel_start_goal :
    ¬ winkler_two_eq_bound_rel winkler_two_eq_bound_start winkler_two_eq_bound_goal := by
  rintro ⟨i, hi, x, y, z, w, hne, h1, h2, h3, h4, h5⟩
  have hi0 : i = 0 := by omega
  subst hi0
  change s(1, 1) = s(x, z) at h1
  change s(0, 0) = s(y, z) at h3
  rw [Sym2.eq_iff] at h1 h3
  rcases h1 with (⟨rfl, rfl⟩ | ⟨rfl, rfl⟩)
  · rcases h3 with (⟨rfl, h⟩ | ⟨h, rfl⟩) <;> revert h <;> decide
  · rcases h3 with (⟨rfl, h⟩ | ⟨h, rfl⟩) <;> revert h <;> decide

lemma winkler_two_eq_bound_not_rel_goal_start :
    ¬ winkler_two_eq_bound_rel winkler_two_eq_bound_goal winkler_two_eq_bound_start := by
  rintro ⟨i, hi, x, y, z, w, hne, h1, h2, h3, h4, h5⟩
  have hi0 : i = 0 := by omega
  subst hi0
  change s(0, 0) = s(x, z) at h1
  change s(1, 1) = s(y, z) at h3
  rw [Sym2.eq_iff] at h1 h3
  rcases h1 with (⟨rfl, rfl⟩ | ⟨rfl, rfl⟩)
  · rcases h3 with (⟨rfl, h⟩ | ⟨h, rfl⟩) <;> revert h <;> decide
  · rcases h3 with (⟨rfl, h⟩ | ⟨h, rfl⟩) <;> revert h <;> decide

lemma winkler_two_eq_bound_not_adj_start_goal :
    ¬ winkler_two_eq_bound_G.Adj winkler_two_eq_bound_start winkler_two_eq_bound_goal := by
  rw [winkler_two_eq_bound_G, SimpleGraph.fromRel_adj]
  rintro ⟨-, h | h⟩
  · exact winkler_two_eq_bound_not_rel_start_goal h
  · exact winkler_two_eq_bound_not_rel_goal_start h

lemma winkler_two_eq_bound_start_ne_goal :
    winkler_two_eq_bound_start ≠ winkler_two_eq_bound_goal := by
  intro h
  have h0 := congr_fun h 0
  revert h0
  decide

/-- Winkler's card-sorting puzzle requires 2 moves to reverse 2 bins of pairs of cards, attaining the lower bound. -/
theorem winkler_two_eq_bound :
  (SimpleGraph.fromRel fun (c1 c2 : Fin 2 → Sym2 (Fin 2)) =>
    ∃ (i : ℕ) (hi : i + 1 < 2) (x y z w : Fin 2),
      x ≠ y ∧
      c1 ⟨i, Nat.lt_of_succ_lt hi⟩ = s(x, z) ∧
      c1 ⟨i + 1, hi⟩ = s(y, w) ∧
      c2 ⟨i, Nat.lt_of_succ_lt hi⟩ = s(y, z) ∧
      c2 ⟨i + 1, hi⟩ = s(x, w) ∧
      ∀ (j : Fin 2), j.val ≠ i → j.val ≠ i + 1 → c2 j = c1 j).dist
    (fun i => s(Fin.rev i, Fin.rev i))
    (fun i => s(i, i)) = 2 := by
  change winkler_two_eq_bound_G.dist winkler_two_eq_bound_start winkler_two_eq_bound_goal = 2
  let p : winkler_two_eq_bound_G.Walk winkler_two_eq_bound_start winkler_two_eq_bound_goal :=
    SimpleGraph.Walk.cons winkler_two_eq_bound_adj_start_mid
      (SimpleGraph.Walk.cons winkler_two_eq_bound_adj_mid_goal .nil)
  have hle : winkler_two_eq_bound_G.dist winkler_two_eq_bound_start winkler_two_eq_bound_goal ≤ 2 :=
    winkler_two_eq_bound_G.dist_le p
  have hr : winkler_two_eq_bound_G.Reachable winkler_two_eq_bound_start winkler_two_eq_bound_goal := ⟨p⟩
  have hgt : 1 < winkler_two_eq_bound_G.dist winkler_two_eq_bound_start winkler_two_eq_bound_goal :=
    hr.one_lt_dist_of_ne_of_not_adj winkler_two_eq_bound_start_ne_goal
      winkler_two_eq_bound_not_adj_start_goal
  omega
