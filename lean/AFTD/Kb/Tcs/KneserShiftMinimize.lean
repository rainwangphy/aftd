import AFTD.Prelude
import AFTD.Kb.Tcs.KneserShiftIntersecting
import AFTD.Kb.Tcs.KneserShiftDisjoint
import AFTD.Kb.Tcs.KneserShiftPotential
import AFTD.Kb.Tcs.KneserShiftUniform

/-!
# kneser_shift_minimize

Topic: combinatorics   Node: 2251e9690e59

Provenance: helper lemma. OP-4583, kneser_induced_bipartite_maximum. Opposite shifts for two intersecting families, arXiv:2612.43430, and the prefix-count order.

Two intersecting families of k-sets on the first N positions can be replaced by disjoint intersecting color classes with the same union size that are fixed by each pair of opposite compressions.
-/

open Finset in
theorem kneser_shift_minimize {N k : ℕ} (A B : Finset (Finset ℕ))
    (uniform : ∀ X ∈ A ∪ B, X ⊆ range N ∧ X.card = k)
    (ai : ∀ X ∈ A, ∀ Y ∈ A, ¬Disjoint X Y)
    (bi : ∀ X ∈ B, ∀ Y ∈ B, ¬Disjoint X Y) :
    ∃ R S : Finset (Finset ℕ), (A ∪ B).card = (R ∪ S).card ∧ Disjoint R S ∧
      (∀ X ∈ R ∪ S, X ⊆ range N ∧ X.card = k) ∧
      (∀ X ∈ R, ∀ Y ∈ R, ¬Disjoint X Y) ∧
      (∀ X ∈ S, ∀ Y ∈ S, ¬Disjoint X Y) ∧
      (∀ i j : ℕ, i < j → j < N →
        UV.compression {i} {j} R = R ∧ UV.compression {j} {i} S = S) := by
  classical
  let ok (R S : Finset (Finset ℕ)) : Prop :=
    (A ∪ B).card = (R ∪ S).card ∧ Disjoint R S ∧
    (∀ X ∈ R, X ⊆ range N ∧ X.card = k) ∧ (∀ X ∈ S, X ⊆ range N ∧ X.card = k) ∧
    Set.Intersecting (↑R : Set (Finset ℕ)) ∧ Set.Intersecting (↑S : Set (Finset ℕ))
  let score (R S : Finset (Finset ℕ)) :=
    (∑ X ∈ R, ∑ x ∈ X, x) + (∑ X ∈ S, ∑ x ∈ X, (N-x))
  have possible : ∃ d, ∃ R S, ok R S ∧ score R S = d := by
    refine ⟨_, A, B \ A, ?_, rfl⟩
    exact ⟨by rw [union_sdiff_self_eq_union], disjoint_sdiff_self_right,
      fun X hx => uniform X (mem_union_left _ hx),
      fun X hx => uniform X (mem_union_right _ (mem_sdiff.mp hx).1),
      fun {X} hx {Y} hy => ai X hx Y hy,
      fun {X} hx {Y} hy => bi X (mem_sdiff.mp hx).1 Y (mem_sdiff.mp hy).1⟩
  obtain ⟨R, S, ⟨hc, hd, ur, us, ir, is'⟩, hmin⟩ := Nat.find_spec possible
  refine ⟨R, S, hc, hd, ?_, fun _ hx _ hy => ir hx hy, fun _ hx _ hy => is' hx hy, ?_⟩
  · intro X hx
    exact (mem_union.mp hx).elim (ur X) (us X)
  intro i j hij hj
  have hdis := kneser_shift_disjoint (i := i) (j := j) hd
  have he : ok (UV.compression {i} {j} R) (UV.compression {j} {i} S) := by
    refine ⟨?_, hdis, kneser_shift_uniform (hij.trans hj) ur,
      kneser_shift_uniform hj us, kneser_shift_intersecting ir, kneser_shift_intersecting is'⟩
    rw [hc, card_union_of_disjoint hd, card_union_of_disjoint hdis, UV.card_compression,
      UV.card_compression]
  have hle : score R S ≤ score (UV.compression {i} {j} R) (UV.compression {j} {i} S) := by
    rw [hmin]
    exact Nat.find_min' possible ⟨_, _, he, rfl⟩
  obtain ⟨ha, ea⟩ := kneser_shift_potential (i := i) (j := j) R (fun x => x) hij
  obtain ⟨hb, eb⟩ := kneser_shift_potential (i := j) (j := i) S (fun x => N-x) (by omega)
  dsimp only [score] at hle
  exact ⟨ea (by omega), eb (by omega)⟩
