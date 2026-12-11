import AFTD.Prelude
import AFTD.Kb.Tcs.AlternatingTransitiveCount
import AFTD.Kb.Tcs.DigraphIsTournament
import AFTD.Kb.Tcs.IsAlternatingTransitiveSet

/-!
# op3412_alternating_transitive_count_two_le

Topic: combinatorics   Node: 4dd7913849d0

Provenance: formalization of a published result. Source: arXiv:2612.14000 Sec. 9.3, A parity identity for tournaments and the inducibility of carousels

For every natural number n, every tournament T on Fin n, and every 2-colouring c : Fin n → Bool, the number of alternating transitive 2-sets is at most n^2 / 4.
-/

open scoped Classical in
private lemma op3412_alternating_transitive_count_two_le_extract
    {n : ℕ} (T : Digraph (Fin n)) (c : Fin n → Bool) (X : Finset (Fin n))
    (hX : is_alternating_transitive_set T c 2 X) :
    ∃ p : Fin n × Fin n, p.1 ∈ X ∧ p.2 ∈ X ∧ c p.1 = true ∧ c p.2 = false ∧ X = {p.1, p.2} := by
  unfold is_alternating_transitive_set at hX
  obtain ⟨hcard, f, hfinj, himg, hadj, hcol⟩ := hX
  have himg2 : Finset.image f Finset.univ = {f 0, f 1} := by
    ext x
    simp only [Finset.mem_image, Finset.mem_univ, Finset.mem_insert, Finset.mem_singleton, true_and]
    constructor
    · rintro ⟨i, rfl⟩
      fin_cases i
      · left; rfl
      · right; rfl
    · rintro (rfl | rfl)
      · exact ⟨0, rfl⟩
      · exact ⟨1, rfl⟩
  have hXeq : X = {f 0, f 1} := by rw [← himg, himg2]
  have h01 : f (0 : Fin 2) ≠ f (1 : Fin 2) := by
    intro h; have := hfinj h; exact absurd this (by decide)
  have hcol01 : c (f 0) ≠ c (f 1) := by
    have := hcol 0 (by norm_num); simpa using this
  have hmem0 : f (0:Fin 2) ∈ X := by rw [hXeq]; simp
  have hmem1 : f (1:Fin 2) ∈ X := by rw [hXeq]; simp
  cases hc0 : c (f 0) with
  | true =>
    refine ⟨(f 0, f 1), hmem0, hmem1, hc0, ?_, hXeq⟩
    rw [hc0] at hcol01; simpa using hcol01
  | false =>
    have hc1 : c (f 1) = true := by rw [hc0] at hcol01; simpa using hcol01
    exact ⟨(f 1, f 0), hmem1, hmem0, hc1, hc0, by rw [hXeq]; simp [Finset.pair_comm]⟩

/-- The number of alternating transitive 2-sets in an n-vertex 2-coloured tournament is at most n^2 / 4. -/
theorem op3412_alternating_transitive_count_two_le :
    ∀ (n : ℕ) (T : Digraph (Fin n)) (hT : digraph_is_tournament T) (c : Fin n → Bool),
      alternating_transitive_count T c 2 ≤ (n ^ 2) / 4 := by
  intro n T hT c
  classical
  let S : Finset (Finset (Fin n)) :=
    (Finset.powersetCard 2 Finset.univ).filter (fun X => is_alternating_transitive_set T c 2 X)
  have hScard : alternating_transitive_count T c 2 = S.card := rfl
  let A : Finset (Fin n) := Finset.univ.filter (fun v => c v = true)
  let B : Finset (Fin n) := Finset.univ.filter (fun v => ¬ c v = true)
  have hsum : A.card + B.card = n := by
    have h := Finset.card_filter_add_card_filter_not (s := (Finset.univ : Finset (Fin n))) (p := fun v => c v = true)
    simp only [A, B]
    rw [h, Finset.card_univ, Fintype.card_fin]
  have key : ∀ X ∈ S, ∃ p : Fin n × Fin n, p.1 ∈ X ∧ p.2 ∈ X ∧ c p.1 = true ∧ c p.2 = false ∧ X = {p.1, p.2} := by
    intro X hX
    refine op3412_alternating_transitive_count_two_le_extract T c X ?_
    have := hX
    simp only [S, Finset.mem_filter] at this
    exact this.2
  let g : ↥S → ↥(A ×ˢ B) := fun X =>
    ⟨Classical.choose (key X.val X.property),
      by
        have hp := Classical.choose_spec (key X.val X.property)
        rw [Finset.mem_product]
        refine ⟨?_, ?_⟩
        · rw [Finset.mem_filter]; exact ⟨Finset.mem_univ _, hp.2.2.1⟩
        · rw [Finset.mem_filter]; exact ⟨Finset.mem_univ _, Bool.eq_false_iff.mp hp.2.2.2.1⟩⟩
  have hinj : Function.Injective g := by
    intro X Y hXY
    have hval : Classical.choose (key X.val X.property) = Classical.choose (key Y.val Y.property) :=
      Subtype.ext_iff.mp hXY
    apply Subtype.ext
    have hXeq := (Classical.choose_spec (key X.val X.property)).2.2.2.2
    have hYeq := (Classical.choose_spec (key Y.val Y.property)).2.2.2.2
    rw [hXeq, hYeq, hval]
  have hle : S.card ≤ (A ×ˢ B).card := Finset.card_le_card_of_injective hinj
  rw [Finset.card_product] at hle
  have hineq : A.card * B.card ≤ n ^ 2 / 4 := by
    rw [Nat.le_div_iff_mul_le (by norm_num)]
    have hsq : (A.card + B.card) ^ 2 = n ^ 2 := by rw [hsum]
    calc A.card * B.card * 4 = 4 * A.card * B.card := by ring
      _ ≤ (A.card + B.card) ^ 2 := four_mul_le_sq_add _ _
      _ = n ^ 2 := hsq
  rw [hScard]
  exact le_trans hle hineq
