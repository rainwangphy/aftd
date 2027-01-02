import AFTD.Prelude

/-!
# st_count_swap

Topic: graphs   Node: 4fb55ec342d9

Provenance: helper lemma. IN-4005, OP-3769. Conjecture 4 of arXiv:2612.21926. See state/campaigns/revised_st_conjecture.md. Use the parity principle in https://www.sciencedirect.com/science/article/pii/S009589561930125X and the rotation argument of arXiv:2406.07942, Lemma 2.4. See also https://backend.orbit.dtu.dk/ws/portalfiles/portal/138545849/1_s2.0_S0095895617300965_main.pdf, Proposition 1, for the related comparison of cycles.

For a symmetric relation on a finite type, the number of ordered adjacent pairs from A to B equals the number from B to A.
-/

namespace STCount

variable {V : Type*} [Fintype V]

noncomputable def total (R : V → V → Prop) (A B : Set V) : ℕ := by
  classical
  exact ∑ a : V, if a ∈ A then {b | b ∈ B ∧ R a b}.ncard else 0

open scoped Classical

lemma as_sum (R : V → V → Prop) (A B : Set V) :
    total R A B = ∑ a ∈ A.toFinset, {b | b ∈ B ∧ R a b}.ncard := by
  have eq : Finset.univ.filter (fun a => a ∈ A) = A.toFinset := by
    ext a
    simp
  unfold total
  rw [← Finset.sum_filter, eq]

lemma add (R : V → V → Prop) (A B C : Set V) (h : Disjoint A B) :
    total R (A ∪ B) C = total R A C + total R B C := by
  rw [as_sum, as_sum, as_sum, Set.toFinset_union]
  apply Finset.sum_union
  exact Finset.disjoint_left.mpr fun _ ha hb =>
    Set.disjoint_left.mp h (Set.mem_toFinset.mp ha) (Set.mem_toFinset.mp hb)

lemma const (R : V → V → Prop) (A B : Set V) (k : ℕ)
    (h : ∀ a ∈ A, {b | b ∈ B ∧ R a b}.ncard = k) :
    total R A B = A.ncard * k := by
  rw [as_sum]
  calc
    _ = ∑ _a ∈ A.toFinset, k :=
      Finset.sum_congr rfl fun a ha => h a (Set.mem_toFinset.mp ha)
    _ = A.ncard * k := by rw [Finset.sum_const, nsmul_eq_mul, Nat.cast_id, Set.ncard_eq_toFinset_card']

private lemma as_pairs (R : V → V → Prop) (A B : Set V) :
    total R A B = ∑ a ∈ A.toFinset, ∑ b ∈ B.toFinset, if R a b then 1 else 0 := by
  rw [as_sum]
  apply Finset.sum_congr rfl
  intro a _
  have eq : {b | b ∈ B ∧ R a b}.toFinset = B.toFinset.filter (R a) := by
    ext b
    simp
  rw [Set.ncard_eq_toFinset_card', eq, Finset.card_eq_sum_ones, Finset.sum_filter]

end STCount

open STCount

theorem st_count_swap {V : Type*} [Fintype V] (R : V → V → Prop)
    (sym : ∀ ⦃a b⦄, R a b → R b a) (A B : Set V) :
    STCount.total R A B = STCount.total R B A := by
  classical
  rw [as_pairs, as_pairs, Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro b _
  apply Finset.sum_congr rfl
  intro a _
  have h : R a b ↔ R b a := ⟨fun h => sym h, fun h => sym h⟩
  simp only [h]
