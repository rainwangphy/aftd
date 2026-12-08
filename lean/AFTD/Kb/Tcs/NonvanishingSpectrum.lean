import AFTD.Prelude

/-!
# nonvanishing_spectrum

Topic: cryptography   Node: eac50e05f09e

Provenance: formalization of a published result. Source: arXiv:2612.07480 Definition 3.1

For a function F from (ZMod 2)^n to (ZMod 2)^m and k : ℕ, the k-nonvanishing spectrum of F is the multiset, indexed by all nonzero vectors v in (ZMod 2)^m, of the number of nonempty affine subspaces s of (ZMod 2)^n with direction of dimension k such that the sum modulo 2 over all x in s of the dot product ∑ j, v j * F x j is nonzero in ZMod 2.
-/

/-- The k-nonvanishing spectrum of a vectorial function F is the multiset of counts of k-flats on which the sum of each nonzero component function is nonzero in ZMod 2. -/
noncomputable def nonvanishing_spectrum {n m : ℕ} (k : ℕ)
    (F : (Fin n → ZMod 2) → Fin m → ZMod 2) : Multiset ℕ := open Classical in
  Multiset.map
    (fun v : Fin m → ZMod 2 =>
      ((Finset.univ.filter fun (s : AffineSubspace (ZMod 2) (Fin n → ZMod 2)) =>
        (s : Set (Fin n → ZMod 2)).Nonempty ∧ Module.finrank (ZMod 2) s.direction = k).filter
        fun (s : AffineSubspace (ZMod 2) (Fin n → ZMod 2)) =>
          (∑ x : Fin n → ZMod 2, if x ∈ (s : Set (Fin n → ZMod 2)) then ∑ j : Fin m, v j * F x j else 0) ≠ 0).card)
    (Finset.univ.filter (fun v : Fin m → ZMod 2 => v ≠ 0)).val
