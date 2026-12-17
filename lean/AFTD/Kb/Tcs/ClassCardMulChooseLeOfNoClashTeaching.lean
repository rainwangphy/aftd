import AFTD.Prelude
import AFTD.Kb.Tcs.G

/-!
# class_card_mul_choose_le_of_no_clash_teaching

Topic: learning   Node: e3285ff8d4a0

Provenance: original. Related work: OP-3800, arXiv:2612.23478 Lemma 39 and Theorem 2 and arXiv:2612.21318 Proposition 2. ALT 2023, Tournaments, Johnson Graphs and NC-Teaching, Theorems 20 and 21 and Open Problem 2 (arXiv:2205.02792), asks for better bounds on the maximum class size. Pad teaching sets to p coordinates. For every support U of size m, the words whose teaching sets are inside U have distinct restrictions to U. Count the resulting incidences first by words and then by supports and cancel the common binomial factor.

Let X be a finite set of size n and H a class of functions X → Bool. Let p ≤ m ≤ n be natural numbers and T assign a finite subset of X to each binary function. Suppose every member of H is assigned at most p coordinates and each distinct pair in H disagrees on some coordinate in the union of the two assigned sets. Then |H| times C(m,p) is at most C(n,p) times 2^m.
-/

open Finset
open scoped Classical

theorem no_clash_teaching_trace_packing {X : Type*} [Fintype X] (H : Set (X → Bool))
    (T : (X → Bool) → Finset X) (m : ℕ)
    (ht : ∀ h ∈ H, (T h).card ≤ m)
    (hn : ∀ g ∈ H, ∀ h ∈ H, g ≠ h → ∃ x, (x ∈ T g ∨ x ∈ T h) ∧ g x ≠ h x) :
    ∑ h ∈ H.toFinset, (Fintype.card X - (T h).card).choose (m - (T h).card) ≤
      ∑ U ∈ (univ : Finset X).powersetCard m, (U.restrict '' H).ncard := by
  classical
  let L := (univ : Finset X).powersetCard m
  calc
    _ = ∑ h ∈ H.toFinset, ∑ U ∈ L, if T h ⊆ U then 1 else 0 := by
      apply sum_congr rfl
      intro h hh
      rw [← card_filter, card_filter_powersetCard_subset _ _ _ (subset_univ _) (ht h
        (Set.mem_toFinset.mp hh)), card_univ]
    _ = ∑ U ∈ L, ∑ h ∈ H.toFinset, if T h ⊆ U then 1 else 0 := sum_comm
    _ ≤ _ := by
      apply sum_le_sum
      intro U _
      rw [← card_filter, ← Set.ncard_coe_finset]
      refine Set.ncard_le_ncard_of_injOn U.restrict ?_ ?_ (Set.toFinite _)
      · intro g hg
        exact ⟨g, Set.mem_toFinset.mp (mem_filter.mp hg).1, rfl⟩
      · intro g hg h hh he
        obtain ⟨hgH,hgU⟩ := mem_filter.mp hg
        obtain ⟨hhH,hhU⟩ := mem_filter.mp hh
        by_contra hne
        obtain ⟨x,hx,hd⟩ := hn g (Set.mem_toFinset.mp hgH) h (Set.mem_toFinset.mp hhH) hne
        exact hd (congrFun he ⟨x, hx.elim (@hgU x) (@hhU x)⟩)

open Finset

theorem class_card_mul_choose_le_of_no_clash_teaching {X : Type*} [Fintype X] (H : Set (X → Bool))
    (T : (X → Bool) → Finset X) (p m : ℕ) (hp : p ≤ m) (hm : m ≤ Fintype.card X)
    (ht : ∀ h ∈ H, (T h).card ≤ p)
    (hn : ∀ g ∈ H, ∀ h ∈ H, g ≠ h → ∃ x, (x ∈ T g ∨ x ∈ T h) ∧ g x ≠ h x) :
    H.ncard * m.choose p ≤ (Fintype.card X).choose p * 2 ^ m := by
  classical
  let n := Fintype.card X
  have key : ∀ h : X → Bool, ∃ V : Finset X, h ∈ H → T h ⊆ V ∧ V.card = p := by
    intro h
    by_cases hh : h ∈ H
    · obtain ⟨V, h1, _, h2⟩ := exists_subsuperset_card_eq
        (subset_univ _) (ht h hh) (by simpa using hp.trans hm)
      exact ⟨V, fun _ => ⟨h1, h2⟩⟩
    · exact ⟨∅, fun h' => absurd h' hh⟩
  choose V hV using key
  have count : H.ncard * (n - p).choose (m - p) ≤ n.choose m * 2 ^ m := by
    calc
      _ = ∑ h ∈ H.toFinset, (n - (V h).card).choose (m - (V h).card) := by
        rw [sum_congr rfl (g := fun _ => (n-p).choose (m-p)), sum_const, smul_eq_mul,
          ← Set.ncard_coe_finset, Set.coe_toFinset]
        intro h hh
        rw [(hV h (Set.mem_toFinset.mp hh)).2]
      _ ≤ _ := (no_clash_teaching_trace_packing H V m
        (fun h hh => (hV h hh).2.le.trans hp) (by
          intro g hg h hh hne
          obtain ⟨x,hx,hd⟩ := hn g hg h hh hne
          exact ⟨x, hx.imp (@(hV g hg).1 x) (@(hV h hh).1 x), hd⟩)).trans (by
            conv_rhs => rw [show n.choose m = ((univ : Finset X).powersetCard m).card by
              rw [card_powersetCard, card_univ], ← smul_eq_mul, ← sum_const]
            apply sum_le_sum
            intro U hU
            refine (Set.ncard_le_ncard (Set.subset_univ _) (Set.toFinite _)).trans ?_
            rw [Set.ncard_univ, Nat.card_eq_fintype_card, Fintype.card_fun, Fintype.card_bool,
              Fintype.card_coe, (mem_powersetCard.mp hU).2])
  refine le_of_mul_le_mul_right ?_ (Nat.choose_pos (show m - p ≤ n - p from Nat.sub_le_sub_right hm p))
  calc
    _ = H.ncard * (n - p).choose (m - p) * m.choose p := by ac_rfl
    _ ≤ n.choose m * 2 ^ m * m.choose p := Nat.mul_le_mul_right _ count
    _ = n.choose p * 2 ^ m * (n - p).choose (m - p) := by
      rw [mul_right_comm, Nat.choose_mul hp, mul_right_comm]
