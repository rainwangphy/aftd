import AFTD.Prelude
import AFTD.Kb.Tcs.FiniteAddBoundarySubgroup
import AFTD.Kb.Tcs.DyadicCubeLinkCard

/-!
# dyadic_cube_symmetric_diff

Topic: combinatorics   Node: ac674870cf46

Provenance: helper lemma. OP-1987, IN-3655. Projective three-cubes in arXiv:1810.01225, Conjecture 5.1, and arXiv:2611.23559, Proposition 2. Dyadic expansion estimate for the symmetric set of near periods. Uses the coset lemmas from the link estimate.

In a cyclic group of order 2^n, if S has density above 5/24 and contains zero and both signs of an odd element p, then S−S has density at least three eighths.
-/

open Finset DyadSpace
open scoped Pointwise Classical

theorem dyadic_cube_symmetric_diff (n : ℕ) (S : Finset (ZMod (2^n)))
    (h0 : 0 ∈ S) (p : ZMod (2^n)) (hp : p ∈ S) (hm : -p ∈ S) (ho : p.val % 2 = 1)
    (hs : 5 * 2^n < 24 * S.card) :
    3 * 2^n ≤ 8 * (S - S).card := by
  by_contra! hd
  obtain ⟨H, hlt, bound⟩ := finite_add_boundary_subgroup S ⟨0, h0⟩ (by rw [ZMod.card]; omega)
  rw [ZMod.card] at hlt
  have hl := three_cosets H S hlt p hp hm h0 ho
  have hsub : S ⊆ H.carrier.toFinset + S := by
    intro u hu
    exact mem_add.mpr ⟨0, Set.mem_toFinset.mpr H.zero_mem, u, hu, zero_add _⟩
  have hc := card_le_card hsub
  obtain ⟨j, hj⟩ := sub_power H
  have hu := Nat.mul_le_mul_right H.carrier.toFinset.card hl
  rw [← coset_count] at hu
  have h1 : j + 4 ≤ n := by
    by_contra h
    have hh := Nat.pow_le_pow_right (by decide : 0 < 2) (show n ≤ j+3 by omega)
    rw [pow_add] at hh
    norm_num at hh
    omega
  have h2 : n ≤ j + 4 := by
    by_contra h
    have hh := Nat.pow_le_pow_right (by decide : 0 < 2) (show j+5 ≤ n by omega)
    rw [pow_add] at hh
    norm_num at hh
    omega
  have hh : 2^n = 2^j * 16 := by rw [le_antisymm h2 h1, pow_add]; norm_num
  rcases eq_or_lt_of_le hl with h3|h4
  · rw [coset_count, ← h3] at hc
    omega
  · have hw := Nat.mul_le_mul_right H.carrier.toFinset.card (show
        4 ≤ (S.image (QuotientAddGroup.mk' H)).card from h4)
    rw [← coset_count] at hw
    omega
