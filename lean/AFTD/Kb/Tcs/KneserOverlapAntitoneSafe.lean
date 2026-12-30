import AFTD.Prelude

/-!
# kneser_overlap_antitone_safe

Topic: combinatorics   Node: f81f9aec7c16

Provenance: helper lemma. OP-4583, kneser_induced_bipartite_maximum, arXiv:2612.42004 Conjecture 4. Joint changes of both colors at a shared endpoint. Experiments 94450, 94453 and 94459.

With any natural antitone cutoff a, accept a set X on an m-point block at shared trace T if |X|≥a(T) and either the mark p lies in X or m<|X|+a(T complement). For two accepted sets whose shared traces are disjoint the exclusive sets intersect.
-/

open Finset in
theorem kneser_overlap_antitone_safe {m h : ℕ} (p : Fin m)
    (a : Finset (Fin h) → ℕ) (ha : Antitone a)
    (T U : Finset (Fin h)) (X Y : Finset (Fin m))
    (hx : a T ≤ X.card ∧ (p ∈ X ∨ m < X.card + a Tᶜ))
    (hy : a U ≤ Y.card ∧ (p ∈ Y ∨ m < Y.card + a Uᶜ))
    (hd : Disjoint T U) : ¬Disjoint X Y := by
  intro hXY
  have hUX : U ⊆ Tᶜ := by
    intro x hxU
    simp only [Finset.mem_compl]
    intro hxT
    exact Finset.disjoint_left.mp hd hxT hxU
  have hTY : T ⊆ Uᶜ := by
    intro x hxT
    simp only [Finset.mem_compl]
    intro hxU
    exact Finset.disjoint_left.mp hd hxT hxU
  have hcard_le : X.card + Y.card ≤ m := by
    rw [← Finset.card_union_of_disjoint hXY]
    simpa using Finset.card_le_univ (X ∪ Y)
  have hcomp_T_le_U : a Tᶜ ≤ a U := ha hUX
  have hcomp_U_le_T : a Uᶜ ≤ a T := ha hTY
  rcases hx with ⟨hxT, hpX | hxsecond⟩
  · rcases hy with ⟨hyU, hpY | hysecond⟩
    · exact Finset.disjoint_left.mp hXY hpX hpY
    · have hcomp_le : a Uᶜ ≤ X.card := le_trans hcomp_U_le_T hxT
      omega
  · rcases hy with ⟨hyU, hpY | hysecond⟩
    · have hcomp_le : a Tᶜ ≤ Y.card := le_trans hcomp_T_le_U hyU
      omega
    · have hcomp_le : a Tᶜ ≤ Y.card := le_trans hcomp_T_le_U hyU
      omega
