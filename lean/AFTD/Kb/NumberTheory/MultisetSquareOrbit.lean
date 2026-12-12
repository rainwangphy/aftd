import AFTD.Prelude
import AFTD.Kb.NumberTheory.IntSquareSymmetry

/-!
# multiset_square_orbit

Topic: elementary_number_theory   Node: 3d8d4a82f749

Provenance: original. Related work: arXiv:2610.16562

The finite set (Finset) of multisets obtained by mapping a multiset S of integer pairs in the plane under the eight square symmetries int_square_symmetry e₁ e₂ sw for (e₁, e₂, sw) in (Finset.univ : Finset (ℤˣ × ℤˣ × Bool)).
-/

/-- The orbit of a multiset in ℤ² under the eight square symmetries as a Finset. -/
def multiset_square_orbit (S : Multiset (ℤ × ℤ)) : Finset (Multiset (ℤ × ℤ)) :=
  (Finset.univ : Finset (ℤˣ × ℤˣ × Bool)).image (fun ⟨e₁, e₂, sw⟩ => S.map (int_square_symmetry e₁ e₂ sw))
