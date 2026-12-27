import AFTD.Prelude
import AFTD.Kb.Tcs.ColoringProfileIndepRecurrence
import AFTD.Kb.Tcs.ColoringProfileCoveredGraph
import AFTD.Kb.Tcs.GraphIndepPoly

/-!
# coloring_profile_triple_eval

Topic: information   Node: 82fb8e019d22

Provenance: helper lemma. OP-4256, IN-2886. Proposed extension of arXiv:2612.29650 Theorem 11 to arbitrary row sizes via arXiv:2612.27023 Theorem IV.13. Three-channel evaluation allowing arbitrary sizes.

For three rows X,Y,Z covering Fin n write h for the triple intersection size, a,b,c for the numbers of letters in just two rows missing X,Y,Z respectively, and p,q,r for the numbers found only in X,Y,Z. At −z the independence polynomial is (1−pz)(1−qz)(1−rz)−z(h+a(1−pz)+b(1−qz)+c(1−rz)).
-/

set_option autoImplicit false
set_option relaxedAutoImplicit false

namespace ColoringThree
open Finset
set_option maxHeartbeats 1000000

/-- Add a clique whose letters leave the same allowed set among the old letters. -/
lemma addClass {n : ℕ} {z : ℝ} {W : Finset (Fin n) → ℝ} {N : Fin n → Finset (Fin n)}
    (step : ∀ (T : Finset (Fin n)) (x : Fin n), x ∉ T →
      W (insert x T) = W T - z * W (T \ N x))
    (T S U : Finset (Fin n))
    (h : ∀ x y : Fin n, x ∈ S →
      (y ∈ S → y ∉ T ∧ y ∈ N x) ∧ ((y ∈ T ∧ y ∉ N x) ↔ y ∈ U)) :
    W (T ∪ S) = W T - (S.card : ℝ) * z * W U := by
  induction S using Finset.induction_on with
  | empty => simp
  | @insert x S hx ih =>
    have ht := ((h x x (mem_insert_self x S)).1 (mem_insert_self x S)).1
    have hn : x ∉ T ∪ S := fun a => (mem_union.mp a).elim ht hx
    have e : T ∪ insert x S = insert x (T ∪ S) := by
      ext y
      simp only [mem_union, mem_insert]
      tauto
    have del : (T ∪ S) \ N x = U := by
      ext y
      obtain ⟨a,b⟩ := h x y (mem_insert_self x S)
      have hit : y ∈ S → y ∈ N x := fun hy => (a (mem_insert_of_mem hy)).2
      rw [mem_sdiff, mem_union, ← b]
      tauto
    have old := ih (by
      intro w y hw
      obtain ⟨a,b⟩ := h w y (mem_insert_of_mem hw)
      exact ⟨fun hy => a (mem_insert_of_mem hy), b⟩)
    rw [e, step _ _ hn, del, old, card_insert_of_notMem hx]
    push_cast
    ring

end ColoringThree

open Finset ColoringThree in
set_option maxHeartbeats 1800000 in
theorem coloring_profile_triple_eval {n : ℕ} (X Y Z : Finset (Fin n))
    (full : X ∪ Y ∪ Z = Finset.univ) (z : ℝ) :
    let G := coloring_profile_covered_graph {X,Y,Z}
    letI : DecidableRel G.Adj := Classical.decRel _
    (graph_indep_poly G).eval (-z) =
      (1-((X \ (Y ∪ Z)).card:ℝ)*z)*(1-((Y \ (X ∪ Z)).card:ℝ)*z)*
      (1-((Z \ (X ∪ Y)).card:ℝ)*z) -
      z * (((X ∩ Y ∩ Z).card:ℝ) +
        ((Y ∩ Z) \ X).card * (1-((X \ (Y ∪ Z)).card:ℝ)*z) +
        ((X ∩ Z) \ Y).card * (1-((Y \ (X ∪ Z)).card:ℝ)*z) +
        ((X ∩ Y) \ Z).card * (1-((Z \ (X ∪ Y)).card:ℝ)*z)) := by
  classical
  intro G
  obtain ⟨W, hw, hem, recW⟩ :=
    coloring_profile_indep_recurrence ({X,Y,Z} : Finset (Finset (Fin n))) z
  let N (x : Fin n) := (({X,Y,Z} : Finset (Finset (Fin n))).filter (fun I => x ∈ I)).biUnion id
  have step : ∀ (T : Finset (Fin n)) (x : Fin n), x ∉ T →
      W (insert x T) = W T - z * W (T \ N x) := recW
  have near (x y : Fin n) : y ∈ N x ↔
      (x ∈ X ∧ y ∈ X) ∨ (x ∈ Y ∧ y ∈ Y) ∨ (x ∈ Z ∧ y ∈ Z) := by
    simp only [N, mem_biUnion, mem_filter, mem_insert, mem_singleton, id_eq]
    constructor
    · rintro ⟨I, ⟨e,hx⟩, hy⟩
      rcases e with rfl | rfl | rfl <;> tauto
    · rintro (⟨a,b⟩ | ⟨a,b⟩ | ⟨a,b⟩)
      · exact ⟨X, ⟨.inl rfl, a⟩, b⟩
      · exact ⟨Y, ⟨.inr (.inl rfl), a⟩, b⟩
      · exact ⟨Z, ⟨.inr (.inr rfl), a⟩, b⟩
  let P := X \ (Y ∪ Z)
  let Q := Y \ (X ∪ Z)
  let R := Z \ (X ∪ Y)
  let A := (Y ∩ Z) \ X
  let B := (X ∩ Z) \ Y
  let C := (X ∩ Y) \ Z
  let H := X ∩ Y ∩ Z
  have cover : P ∪ Q ∪ R ∪ A ∪ B ∪ C ∪ H = univ := by
    rw [← full]
    ext x
    simp only [P, Q, R, A, B, C, H, mem_sdiff, mem_union, mem_inter]
    tauto
  have p : W P = 1 - (P.card : ℝ)*z := by
    have e := addClass step ∅ P ∅ (by
      intro x y
      simp only [P, mem_sdiff, mem_union, notMem_empty, near]
      tauto)
    simpa only [empty_union, hem, mul_one] using e
  have q : W Q = 1 - (Q.card : ℝ)*z := by
    have e := addClass step ∅ Q ∅ (by
      intro x y
      simp only [Q, mem_sdiff, mem_union, notMem_empty, near]
      tauto)
    simpa only [empty_union, hem, mul_one] using e
  have r : W R = 1 - (R.card : ℝ)*z := by
    have e := addClass step ∅ R ∅ (by
      intro x y
      simp only [R, mem_sdiff, mem_union, notMem_empty, near]
      tauto)
    simpa only [empty_union, hem, mul_one] using e
  have pq := addClass step P Q P (by
    intro x y
    simp only [P, Q, mem_sdiff, mem_union, near]
    tauto)
  have pqr := addClass step (P ∪ Q) R (P ∪ Q) (by
    intro x y
    simp only [P, Q, R, mem_sdiff, mem_union, near]
    tauto)
  have a := addClass step (P ∪ Q ∪ R) A P (by
    intro x y
    simp only [P, Q, R, A, mem_sdiff, mem_union, mem_inter, near]
    tauto)
  have b := addClass step (P ∪ Q ∪ R ∪ A) B Q (by
    intro x y
    simp only [P, Q, R, A, B, mem_sdiff, mem_union, mem_inter, near]
    tauto)
  have c := addClass step (P ∪ Q ∪ R ∪ A ∪ B) C R (by
    intro x y
    simp only [P, Q, R, A, B, C, mem_sdiff, mem_union, mem_inter, near]
    tauto)
  have h := addClass step (P ∪ Q ∪ R ∪ A ∪ B ∪ C) H ∅ (by
    intro x y
    simp only [P, Q, R, A, B, C, H, mem_sdiff, mem_union, mem_inter, notMem_empty, near]
    tauto)
  change (graph_indep_poly
    (coloring_profile_covered_graph ({X,Y,Z} : Finset (Finset (Fin n))))).eval (-z) = _
  rw [← hw, ← cover, h, c, b, a, pqr, pq, p, q, r, hem]
  unfold P Q R A B C H
  ring
