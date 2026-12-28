import AFTD.Prelude

/-!
# half_bundle_path_reservations

Topic: fair_division   Node: 8b7533e72569

Provenance: helper lemma. OP-4146, IN-3199. Common deterministic recursion of short-paths.md and rank-paths.md for half_bundle_price_two_exception_reserve.

Consider vertices 0 through n+1 with requests D and grant predicates win. On each interior request, every two-set cover has a winning side. Winning endpoint subsets are A and B. Edge j from j−1 to j reserves R(j), which at the last edge is disjoint from B. List A at index zero, R(j) on interior indices and the union of the last reservation with B at n+1. Suppose every two occurrences of a good at indices i<j in this list are separated by a request D(k) omitting it with 1 ≤ k, i ≤ k and k < j. Then on some edge the adjacent requests have disjoint winning subsets that both avoid the reservation on that edge.
-/

open Finset
set_option maxHeartbeats 1400000

theorem half_bundle_path_reservations
    {n m : ℕ} (D R : ℕ → Finset (Fin m)) (win : ℕ → Finset (Fin m) → Prop)
    (A B : Finset (Fin m))
    (ha : A ⊆ D 0) (hb : B ⊆ D (n+1)) (wa : win 0 A) (wb : win (n+1) B)
    (cover : ∀ j, 1 ≤ j → j ≤ n → ∀ X Y, D j ⊆ X ∪ Y → win j X ∨ win j Y)
    (last : Disjoint (R (n+1)) B)
    (gap : let L := fun j => if j = 0 then A else
        if j = n+1 then R j ∪ B else R j
      ∀ i j, i < j → j ≤ n+1 → ∀ e ∈ L i, e ∈ L j →
        ∃ k, 1 ≤ k ∧ i ≤ k ∧ k < j ∧ e ∉ D k) :
    ∃ j, 1 ≤ j ∧ j ≤ n+1 ∧ ∃ X ⊆ D (j-1), ∃ Y ⊆ D j,
      win (j-1) X ∧ win j Y ∧ Disjoint X Y ∧ Disjoint (X ∪ Y) (R j) := by
  classical
  let L := fun j => if j = 0 then A else if j = n+1 then R j ∪ B else R j
  let G (i : ℕ) := univ.filter fun e : Fin m =>
    ∃ a, a ≤ i ∧ e ∈ L a ∧ ∀ k, 1 ≤ k → a ≤ k → k ≤ i → e ∈ D k
  have start : G 0 = A := by
    ext e
    simp [G,L]
    intro _ k hk hk0
    omega
  have sub (i : ℕ) : G i ⊆ D i := by
    rcases i with _|i
    · exact start ▸ ha
    intro e he
    obtain ⟨a,h,_,hall⟩ := (mem_filter.mp he).2
    exact hall _ (by omega) h le_rfl
  have skip (i : ℕ) (hi : i ≤ n) : Disjoint (G i) (L (i+1)) := by
    apply disjoint_left.mpr
    intro e he he'
    obtain ⟨a,h,hmem,hall⟩ := (mem_filter.mp he).2
    obtain ⟨k,hk,hk',hki,hno⟩ := gap a (i+1) (by omega) (by omega) e hmem he'
    exact hno (hall k hk hk' (by omega))
  by_contra bad
  have propagate (i : ℕ) (hi : i ≤ n) : win i (G i) := by
    induction i with
    | zero => rwa [start]
    | succ i ih =>
      let Y := D (i+1) \ (G i ∪ R (i+1))
      have heq : L (i+1) = R (i+1) := by simp [L,show i ≠ n by omega]
      have hcov : D (i+1) ⊆ G (i+1) ∪ Y := by
        intro e he
        by_cases h : e ∈ G i ∪ R (i+1)
        · apply mem_union_left
          refine mem_filter.mpr ⟨mem_univ _,?_⟩
          rcases mem_union.mp h with h|h
          · obtain ⟨a,h,hmem,hall⟩ := (mem_filter.mp h).2
            refine ⟨a,by omega,hmem,?_⟩
            intro k hk hka hki
            rcases eq_or_ne k (i+1) with rfl|hne
            · exact he
            exact hall k hk hka (by omega)
          refine ⟨i+1,le_rfl,heq.symm ▸ h,?_⟩
          intro k _ ha hb
          rwa [le_antisymm hb ha]
        exact mem_union_right _ (mem_sdiff.mpr ⟨he,h⟩)
      rcases cover (i+1) (by omega) hi _ _ hcov with h|h
      · exact h
      exfalso
      apply bad
      refine ⟨i+1,by omega,by omega,G i,sub i,Y,sdiff_subset,ih (by omega),h,?_,?_⟩
      · exact disjoint_left.mpr fun _ hx hy => (mem_sdiff.mp hy).2 (mem_union_left _ hx)
      apply disjoint_union_left.mpr
      exact ⟨heq ▸ skip i (by omega),
        disjoint_left.mpr fun _ hy hz => (mem_sdiff.mp hy).2 (mem_union_right _ hz)⟩
  have ht := skip n le_rfl
  have hl : L (n+1) = R (n+1) ∪ B := by simp [L]
  rw [hl,disjoint_union_right] at ht
  exact bad ⟨n+1,by omega,le_rfl,G n,sub n,B,hb,propagate n le_rfl,wb,ht.2,
    disjoint_union_left.mpr ⟨ht.1,last.symm⟩⟩
