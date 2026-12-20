import AFTD.Prelude

/-!
# cross_number_one_free_even_multiset

Topic: elementary_number_theory   Node: cdb7b7198d15

Provenance: helper lemma. step towards cross_number_one_free_sequence_even_exists

The multiset S over (ZMod n)^r consisting of n - 1 copies of each nonzero {0,1}^r vector and n / 2 - 1 copies of -e_1.
-/

/-- The extremal multiset S over (ZMod n)^r consisting of n - 1 copies of each nonzero {0,1}^r vector and n / 2 - 1 copies of -e_1. -/
def cross_number_one_free_even_multiset (r n : ℕ) (hr : 1 ≤ r) : Multiset (Fin r → ZMod n) := (n - 1) • (((Finset.univ : Finset (Fin r → Bool)).erase (fun _ => false)).image
    (fun b i => if b i then (1 : ZMod n) else 0)).val +
  (n / 2 - 1) • { (fun i => if i = ⟨0, hr⟩ then (-1 : ZMod n) else 0) }
