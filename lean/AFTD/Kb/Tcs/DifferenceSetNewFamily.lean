import AFTD.Prelude

/-!
# difference_set_new_family

Topic: combinatorics   Node: b15f234ba030

Provenance: formalization of a published result. Source: arXiv:2612.07668 Theorem 10, Eq. (3)

For a prime p, natural numbers r, t, M with M ≠ 0, a finite subset R of ZMod ((t - 1) * (t + 1) * M), a family of linear forms f : Fin t → (Fin r → ZMod p) →ₗ[ZMod p] ZMod p, and constants c : Fin t → ZMod p, difference_set_new_family R f c is the Finset of pairs p_elem in (Fin r → ZMod p) × ZMod ((t + 1) * M) for which there exist i in ZMod ((t - 1) * (t + 1) * M) with i ∈ R and j : Fin t such that p_elem.2 = (i.val : ZMod ((t + 1) * M)) + ((j.val + 1 : ℕ) : ZMod ((t + 1) * M)) * (M : ZMod ((t + 1) * M)) and f j p_elem.1 = (i.val : ZMod p) + c j.
-/

open Classical in
/-- The difference set in V × ZMod ((t + 1) * M) constructed in Theorem 10 of arXiv:2612.07668. -/
def difference_set_new_family
    {p r t M : ℕ} [Fact (Nat.Prime p)] [NeZero M]
    (R : Finset (ZMod ((t - 1) * (t + 1) * M)))
    (f : Fin t → (Fin r → ZMod p) →ₗ[ZMod p] ZMod p)
    (c : Fin t → ZMod p) :
    Finset ((Fin r → ZMod p) × ZMod ((t + 1) * M)) := Finset.filter
    (fun p_elem =>
      ∃ (i : ZMod ((t - 1) * (t + 1) * M)) (_ : i ∈ R) (j : Fin t),
        p_elem.2 = (i.val : ZMod ((t + 1) * M)) + ((j.val + 1 : ℕ) : ZMod ((t + 1) * M)) * (M : ZMod ((t + 1) * M)) ∧
        f j p_elem.1 = (i.val : ZMod p) + c j)
    Finset.univ
