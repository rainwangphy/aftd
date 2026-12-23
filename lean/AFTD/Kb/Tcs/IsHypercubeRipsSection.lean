import AFTD.Prelude

/-!
# is_hypercube_rips_section

Topic: combinatorics   Node: 0748207c5787

Provenance: formalization of a published result. Source: arXiv:2309.06222, Non-Example 7.4

A subset S of {0,1}^n is a section at scale r if S is either a coordinate (r+1)-subcube (determined by r+1 free coordinates and fixed values on the rest), or r is even and S is one of the two parity classes on the free coordinates of a coordinate (r+2)-subcube.
-/

/-- A section of the binary hypercube at scale r is either a coordinate (r+1)-subcube, or, when r is even, one of the two parity classes on the free coordinates of a coordinate (r+2)-subcube. -/
def is_hypercube_rips_section (n r : ℕ) (S : Finset (Fin n → Bool)) : Prop := (∃ (I : Finset (Fin n)) (v : Fin n → Bool),
    I.card = r + 1 ∧
    S = Finset.univ.filter (fun x => ∀ j, j ∉ I → x j = v j)) ∨
  (Even r ∧ ∃ (I : Finset (Fin n)) (v : Fin n → Bool) (p : Bool),
    I.card = r + 2 ∧
    S = Finset.univ.filter (fun x =>
      (∀ j, j ∉ I → x j = v j) ∧
      decide (Even (I.filter (fun j => x j)).card) = p))
